import assert from "node:assert/strict";
import test from "node:test";
import {formatWitness} from "../web/certificates/witness.mjs";

test("formats JSON without changing exact numbers, escapes, or key ordering", () => {
  const raw = String.raw` {"ainvs":[9007199254740993123456789,-0],"rows":[{"value":1.400E-02}],"\u0065xtra":"<tag> \"line\" \n","empty":{}} `;
  const {fields, lines} = formatWitness(raw);
  assert.equal(lines.map(line => line.map(token => token.text).join("")).join("\n"), String.raw`{
  "ainvs": [
    9007199254740993123456789,
    -0
  ],
  "rows": [
    {
      "value": 1.400E-02
    }
  ],
  "\u0065xtra": "<tag> \"line\" \n",
  "empty": {}
}`);
  assert.deepEqual(fields, [
    {name: "ainvs", line: 2},
    {name: "rows", line: 6},
    {name: "extra", line: 11},
    {name: "empty", line: 12},
  ]);
  assert.ok(lines[2].some(token => token.kind === "number"));
  assert.ok(lines[10].some(token => token.kind === "string"));
});
