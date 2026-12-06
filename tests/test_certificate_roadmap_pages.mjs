import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const repo = fileURLToPath(new URL("../", import.meta.url));

const generated = [
  "docs/roadmaps/lmfdb-field-contracts.json",
  "web/certificates/fixture-field-coverage.json",
  "web/certificates/field-dependency-roadmap.json",
];
const skip = generated.every((path) => existsSync(join(repo, path)))
  ? false : "run make test-certificate-reports";

test("normal Pages assembly publishes the roadmap with its data and source revision", { skip }, (t) => {
  const scratch = mkdtempSync(join(tmpdir(), "certificate-pages-"));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const bin = join(scratch, "bin");
  const site = join(scratch, "site");
  mkdirSync(bin);
  // The site command can assemble a companion without published batch releases.
  writeFileSync(join(bin, "gh"), "#!/bin/sh\ntest \"$1\" = api || exit 1\nprintf '[[]]\\n'\n", {
    mode: 0o700,
  });
  const revision = "a".repeat(40);
  const command = ["run", "--locked", "verified-lmfdb", "reports", "publish-catalog", "site"];
  const result = spawnSync("uv", [...command, "", site], {
    cwd: repo,
    env: {
      ...process.env,
      PATH: `${bin}:${process.env.PATH}`,
      GITHUB_REPOSITORY: "khwilson/verified-lcalc",
      GITHUB_SHA: revision,
    },
    encoding: "utf8",
  });
  assert.equal(result.status, 0, result.stderr);

  const read = (file) => readFileSync(join(site, file), "utf8");
  const roadmap = read("roadmap.html");
  assert.match(roadmap, /src="roadmap\.mjs"/);
  assert.match(roadmap, /href="roadmap\.css"/);
  for (const page of ["index.html", "fixtures.html"]) {
    assert.match(read(page), /href="roadmap\.html"/);
  }
  for (const asset of ["roadmap.mjs", "roadmap.css"]) {
    assert.equal(read(asset), readFileSync(join(repo, "web", "certificates", asset), "utf8"));
  }
  for (const data of ["fixture-field-coverage.json", "field-dependency-roadmap.json"]) {
    const generatedReport = JSON.parse(readFileSync(join(repo, "web", "certificates", data), "utf8"));
    assert.deepEqual(JSON.parse(read(data)), { ...generatedReport, git_revision: revision });
  }
  const contracts = JSON.parse(readFileSync(
    join(repo, "docs", "roadmaps", "lmfdb-field-contracts.json"), "utf8",
  ));
  const knowls = (rows) => rows.map(({ table, field, knowl }) => [table, field, knowl]);
  assert.deepEqual(
    knowls(JSON.parse(read("fixture-field-coverage.json")).fields),
    knowls(contracts),
  );
  assert.deepEqual(JSON.parse(read("catalogs/index.json")), []);
});
