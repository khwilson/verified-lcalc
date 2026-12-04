import assert from "node:assert/strict";
import { test } from "node:test";

test("the published catalogue follows witness deep links and reads saved reports only", async () => {
  const originalFetch = globalThis.fetch;
  const requested = [];
  globalThis.document = { documentElement: { dataset: { catalogueSource: "snapshot" } } };
  globalThis.location = { href: "https://example.org/verified-lcalc/witness.html?curve=11.a1" };
  globalThis.fetch = async (url, options) => {
    assert.equal(options, undefined);
    assert.match(url.pathname, /\/web\/certificates\/witness-data\//);
    requested.push(url.pathname);
    if (url.pathname.endsWith("/index.json")) {
      return Response.json({
        page_size: 1, progress: {checked: 1, generated: 1},
        chunks: [
          {file: "search/0000.json", first_label: "11.a1", last_label: "11.a1",
            min_conductor: 11, max_conductor: 11, facets: [["checked", 0, 1]]},
          {file: "search/0001.json", first_label: "15.a1", last_label: "15.a1",
            min_conductor: 15, max_conductor: 15, facets: [["generated", 1, 1]]},
        ],
      });
    }
    if (url.pathname.endsWith("/0000.json")) {
      return Response.json([{label: "11.a1", conductor: 11, lmfdb_analytic_rank: 0, status: "checked"}]);
    }
    if (url.pathname.endsWith("/0001.json")) {
      return Response.json([{label: "15.a1", conductor: 15, lmfdb_analytic_rank: 1, status: "generated"}]);
    }
    if (url.pathname.endsWith("/audit.json")) return Response.json({status: "missing"});
    return Response.json({label: "11.a1"});
  };
  try {
    const source = await import("../web/certificates/catalogue-source.mjs");
    assert.equal(source.published, true);
    assert.equal(source.witnessLabel(), "11.a1");
    assert.match(source.witnessLink("11.a1").href, /\/web\/certificates\/witness\.html\?curve=11\.a1$/);
    assert.equal(source.catalogueLink("11.a1").searchParams.get("curve"), "11.a1");
    assert.deepEqual(await source.loadCurve("11.a1"), {label: "11.a1"});
    assert.deepEqual(await source.loadAudit("11.a1"), {status: "missing"});
    const first = await source.loadSearch(new URLSearchParams("page=1"));
    assert.equal(first.total, 2);
    assert.deepEqual(first.curves.map(curve => curve.label), ["11.a1"]);
    assert.equal(requested.some(path => path.endsWith("/0001.json")), false);
    const search = await source.loadSearch(new URLSearchParams("q=11&conductor=10-12&rank=0&page=1"));
    assert.deepEqual(search.curves.map(curve => curve.label), ["11.a1"]);
    assert.equal((await source.loadSearch(new URLSearchParams("status=generated&page=1"))).total, 1);
    assert.deepEqual((await source.loadSearch(new URLSearchParams("page=2"))).curves.map(curve => curve.label), ["15.a1"]);
    assert.equal(requested.filter(path => path.endsWith("/index.json")).length, 1);
  } finally {
    globalThis.fetch = originalFetch;
    delete globalThis.document;
    delete globalThis.location;
  }
});
