

local unpack = unpack or table.unpack;

local Step = require("prometheus.step")
local Ast = require("prometheus.ast")
local Scope = require("prometheus.scope")
local RandomStrings = require("prometheus.randomStrings")
local Parser = require("prometheus.parser")
local Enums = require("prometheus.enums")
local logger = require("logger")
local visitast = require("prometheus.visitast");
local util     = require("prometheus.util")
local AstKind = Ast.AstKind;

local EncryptStrings = Step:extend()
EncryptStrings.Description = "This Step will encrypt strings within your Program."
EncryptStrings.Name = "Encrypt Strings"

EncryptStrings.SettingsDescriptor = {}

function EncryptStrings:init(settings) end

function EncryptStrings:CreateEncrypionService()
	local usedSeeds = {};

	-- Two independent additive-congruential generators (power-of-two moduli,
	-- Hull-Dobell-safe odd multipliers/increments), combined by using the
	-- second generator only to pick which high-bit window to read out of the
	-- first. This replaces stock Prometheus's "mod 2^45 LCG + primitive-root
	-- mod 257 multiplicative generator" construction with a differently
	-- shaped one, so a decrypter written against the public algorithm (fixed
	-- moduli 35184372088832 / 257, fixed bit-slice formula) no longer lines
	-- up, even though the external contract (encrypt/genCode) is unchanged.
	-- Verified for round-trip correctness (50k random key/seed/length trials,
	-- IEEE754-double arithmetic) outside this repo; not yet run through the
	-- real Lua pipeline here -- see chat for the exact command to test it.
	local secret_a = math.random(0, 255)       -- initial chain byte
	local secret_b = math.random(0, 63)        -- -> mulA
	local secret_c = math.random(0, 0x7FFFF)    -- -> addA
	local secret_d = math.random(0, 255)       -- -> mulB

	local floor = math.floor

	local MOD_A = 2 ^ 41          -- stock Prometheus uses 2^45 here
	local mulA  = secret_b * 8 + 5 -- odd, == 5 (mod 8); stock uses key*4+1
	local addA  = secret_c * 2 + 1 -- odd

	local MOD_B = 2 ^ 17          -- stock Prometheus uses a prime (257) here
	local mulB  = secret_d * 4 + 5 -- odd
	local addB  = secret_a * 2 + 1 -- odd

	local stateA, stateB

	local function set_seed(seed)
		stateA = seed % MOD_A
		stateB = (seed * 7 + 3) % MOD_B
	end

	local function gen_seed()
		local seed;
		repeat
			seed = math.random(0, 0x3FFFFFF) * 0x40 + math.random(0, 0x3F);
		until not usedSeeds[seed];
		usedSeeds[seed] = true;
		return seed;
	end

	local function next_keystream_byte()
		stateA = (stateA * mulA + addA) % MOD_A
		stateB = (stateB * mulB + addB) % MOD_B
		local lane = stateB % 4
		local shiftBits = 8 + lane * 5 -- one of 8 / 13 / 18 / 23
		return floor(stateA / 2 ^ shiftBits) % 256
	end

	local function encrypt(str)
		local seed = gen_seed();
		set_seed(seed)
		local len = string.len(str)
		local out = {}
		local prevVal = secret_a;
		for i = 1, len do
			local byte = string.byte(str, i);
			out[i] = string.char((byte - next_keystream_byte() - prevVal) % 256);
			prevVal = byte;
		end
		return table.concat(out), seed;
	end

    local function genCode()
        local code = [[
do
	local floor = math.floor
	local random = math.random;
	local char = string.char;
	local charmap = {};

	local nums = {};
	for i = 1, 256 do
		nums[i] = i;
	end

	repeat
		local idx = random(1, #nums);
		local n = table.remove(nums, idx);
		charmap[n] = char(n - 1);
	until #nums == 0;

	local realStrings = {};
	STRINGS = setmetatable({}, {
		__index = realStrings;
		__metatable = nil;
	});
  	function DECRYPT(str, seed)
		local realStringsLocal = realStrings;
		if(realStringsLocal[seed]) then else
			local chars = charmap;
			local stateA = seed % ]] .. tostring(MOD_A) .. [[;
			local stateB = (seed * 7 + 3) % ]] .. tostring(MOD_B) .. [[;
			local len = string.len(str);
			realStringsLocal[seed] = "";
			local prevVal = ]] .. tostring(secret_a) .. [[;
			for i=1, len do
				stateA = (stateA * ]] .. tostring(mulA) .. [[ + ]] .. tostring(addA) .. [[) % ]] .. tostring(MOD_A) .. [[;
				stateB = (stateB * ]] .. tostring(mulB) .. [[ + ]] .. tostring(addB) .. [[) % ]] .. tostring(MOD_B) .. [[;
				local lane = stateB % 4;
				local shiftBits = 8 + lane * 5;
				local ks = floor(stateA / 2 ^ shiftBits) % 256;
				local nextByte = (string.byte(str, i) + ks + prevVal) % 256
				prevVal = nextByte;
				realStringsLocal[seed] = realStringsLocal[seed] .. chars[nextByte + 1];
			end
		end
		return seed;
	end
end]]

		return code;
    end

    return {
        encrypt = encrypt,
        genCode = genCode,
    }
end

function EncryptStrings:apply(ast, pipeline)
    local Encryptor = self:CreateEncrypionService();

	local code = Encryptor.genCode();
	local newAst = Parser:new({ LuaVersion = Enums.LuaVersion.Lua51 }):parse(code);
	local doStat = newAst.body.statements[1];

	local scope = ast.body.scope;
	local decryptVar = scope:addVariable();
	local stringsVar = scope:addVariable();

	doStat.body.scope:setParent(ast.body.scope);

	visitast(newAst, nil, function(node, data)
		if(node.kind == AstKind.FunctionDeclaration) then
			if(node.scope:getVariableName(node.id) == "DECRYPT") then
				data.scope:removeReferenceToHigherScope(node.scope, node.id);
				data.scope:addReferenceToHigherScope(scope, decryptVar);
				node.scope = scope;
				node.id    = decryptVar;
			end
		end
		if(node.kind == AstKind.AssignmentVariable or node.kind == AstKind.VariableExpression) then
			if(node.scope:getVariableName(node.id) == "STRINGS") then
				data.scope:removeReferenceToHigherScope(node.scope, node.id);
				data.scope:addReferenceToHigherScope(scope, stringsVar);
				node.scope = scope;
				node.id    = stringsVar;
			end
		end
	end)

	visitast(ast, nil, function(node, data)
		if(node.kind == AstKind.StringExpression) then
			data.scope:addReferenceToHigherScope(scope, stringsVar);
			data.scope:addReferenceToHigherScope(scope, decryptVar);
			local encrypted, seed = Encryptor.encrypt(node.value);
			return Ast.IndexExpression(Ast.VariableExpression(scope, stringsVar), Ast.FunctionCallExpression(Ast.VariableExpression(scope, decryptVar), {
				Ast.StringExpression(encrypted), Ast.NumberExpression(seed),
			}));
		end
		if(node.kind == AstKind.InterpolatedStringExpression) then

			for _, part in ipairs(node.parts) do
				if(part.kind == "string" and #part.value > 0) then
					data.scope:addReferenceToHigherScope(scope, stringsVar);
					data.scope:addReferenceToHigherScope(scope, decryptVar);
					local encrypted, seed = Encryptor.encrypt(part.value);
					part.kind = "expr";
					part.node = Ast.IndexExpression(Ast.VariableExpression(scope, stringsVar), Ast.FunctionCallExpression(Ast.VariableExpression(scope, decryptVar), {
						Ast.StringExpression(encrypted), Ast.NumberExpression(seed),
					}));
				end
			end
		end
	end)

	table.insert(ast.body.statements, 1, doStat);
	table.insert(ast.body.statements, 1, Ast.LocalVariableDeclaration(scope, util.shuffle{ decryptVar, stringsVar }, {}));
	return ast
end

return EncryptStrings
