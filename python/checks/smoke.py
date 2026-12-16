"""Smoke check for the installed zjson wheel."""

import zjson

assert zjson.loads(b'{"a":[1,true,null,1.5,"x"]}') == {
    "a": [1, True, None, 1.5, "x"]
}
assert zjson.loads(zjson.dumps({"z": [1, 2, 3]})) == {"z": [1, 2, 3]}
assert zjson.dumps({"b": 1, "a": 2}, option=zjson.OPT_SORT_KEYS) == b'{"a":2,"b":1}'
assert zjson.dumps({"a": [1]}, option=zjson.OPT_INDENT_2) == b'{\n  "a": [\n    1\n  ]\n}'
assert zjson.dumps({"a": 1}, option=zjson.OPT_APPEND_NEWLINE) == b'{"a":1}\n'

try:
    zjson.loads(b'{')
except zjson.DecodeError:
    pass
else:
    raise AssertionError("invalid JSON was accepted")

print("zjson smoke: PASS")
