const root = new URL(".", import.meta.url);
export const published = globalThis.document?.documentElement.dataset.catalogueSource === "snapshot";

const apiSuffix = { "detail.json": "", "audit.json": "/audit", "witness.json": "/witness.json" };

function curvePath(label, file) {
  if (!/^[1-9]\d*\.[a-z]+[1-9]\d*$/.test(label)) throw new Error("Enter a valid LMFDB curve label.");
  const path = published ? "witness-data/curves/" + label + "/" + file :
    "api/curves/" + label + apiSuffix[file];
  return new URL(path, root);
}

async function json(url, options) {
  const response = await fetch(url, options);
  if (!response.ok) {
    if (published && response.status === 404) throw new Error("Curve not found in this published snapshot.");
    const result = await response.json();
    throw new Error(result.error || "The catalogue could not be loaded.");
  }
  return response.json();
}

export function catalogueLink(label) {
  const url = new URL(root);
  url.search = new URLSearchParams({ q: label, curve: label }).toString();
  return url;
}

export function witnessLink(label) {
  if (!published) return new URL("curves/" + label + "/witness", root);
  const url = new URL("witness.html", root);
  url.searchParams.set("curve", label);
  return url;
}

export function witnessLabel() {
  const url = new URL(location.href);
  return url.searchParams.get("curve") || (!published ? url.pathname.split("/")[2] : "") || "";
}

export function loadCurve(label) {
  return json(curvePath(label, "detail.json"));
}

export function loadAudit(label, start = false) {
  return json(curvePath(label, "audit.json"), start && !published ? { method: "POST" } : undefined);
}

export function loadWitness(label) {
  return fetch(curvePath(label, "witness.json"));
}

let index;
const searchChunks = new Map();

function loadChunk(file) {
  if (!/^search\/\d{4}\.json$/.test(file)) throw new Error("Invalid search chunk.");
  if (!searchChunks.has(file)) {
    searchChunks.set(file, json(new URL("witness-data/" + file, root)).catch(error => {
      searchChunks.delete(file);
      throw error;
    }));
  }
  return searchChunks.get(file);
}

export async function loadSearch(params) {
  if (!published) return json(new URL("api/curves?" + params, root));
  index ??= json(new URL("witness-data/index.json", root)).catch(error => {
    index = undefined;
    throw error;
  });
  const { chunks, progress, page_size } = await index;
  const label = (params.get("q") || "").trim().toLowerCase();
  const entered = (params.get("conductor") || "").trim().replace("–", "-");
  const rank = params.get("rank");
  const status = params.get("status");
  const page = Number(params.get("page"));
  const bounds = /^([1-9]\d{0,14})(?:-([1-9]\d{0,14}))?$/.exec(entered);
  if (entered && !bounds) throw new Error("Enter a conductor or a range such as 400–500.");
  const low = bounds ? Number(bounds[1]) : 0;
  const high = bounds ? Number(bounds[2] || bounds[1]) : Infinity;
  if (low > high) throw new Error("Enter the lower conductor first.");
  if (!/^[a-z0-9.]{0,40}$/.test(label) || !Number.isInteger(page) || page < 1 || page > 10000) {
    throw new Error("Enter a curve label and a valid page number.");
  }
  if (rank && (!/^\d+$/.test(rank) || Number(rank) > 100)) {
    throw new Error("Enter a nonnegative reference rank.");
  }
  const matchFacet = (rowStatus, rowRank) => (!status || rowStatus === status) &&
    (!rank || rowRank === Number(rank));
  const matchCurve = curve => curve.label.startsWith(label) &&
    curve.conductor >= low && curve.conductor <= high &&
    matchFacet(curve.status, curve.lmfdb_analytic_rank);
  const candidates = chunks.filter(chunk =>
    chunk.min_conductor <= high && chunk.max_conductor >= low &&
    chunk.first_label <= label + "\uffff" && chunk.last_label >= label);
  const partials = await Promise.all(candidates.map(async chunk => {
    const facetCount = chunk.facets.reduce((sum, [rowStatus, rowRank, count]) =>
      sum + (matchFacet(rowStatus, rowRank) ? count : 0), 0);
    if (!facetCount) return { count: 0 };
    // Facet totals are exact when the lexical label and conductor bounds cover the chunk.
    if (chunk.min_conductor >= low && chunk.max_conductor <= high &&
        chunk.first_label.startsWith(label) && chunk.last_label.startsWith(label)) {
      return { count: facetCount, file: chunk.file };
    }
    const rows = (await loadChunk(chunk.file)).filter(matchCurve);
    return { count: rows.length, rows };
  }));
  const total = partials.reduce((sum, group) => sum + group.count, 0);
  const curves = [];
  let skip = (page - 1) * page_size;
  for (const group of partials) {
    if (skip >= group.count) {
      skip -= group.count;
      continue;
    }
    const rows = group.rows ?? (await loadChunk(group.file)).filter(matchCurve);
    curves.push(...rows.slice(skip, skip + page_size - curves.length));
    if (curves.length === page_size) break;
    skip = 0;
  }
  return { curves, total, page_size, progress };
}
