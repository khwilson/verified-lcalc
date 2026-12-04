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
export async function loadSearch(params) {
  if (!published) return json(new URL("api/curves?" + params, root));
  index ??= json(new URL("witness-data/index.json", root)).catch(error => {
    index = undefined;
    throw error;
  });
  const { curves, progress, page_size } = await index;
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
  const matches = curves.filter(curve => curve.label.startsWith(label) &&
    curve.conductor >= low && curve.conductor <= high &&
    (!status || curve.status === status) && (!rank || curve.lmfdb_analytic_rank === Number(rank)));
  return { curves: matches.slice((page - 1) * page_size, page * page_size),
    total: matches.length, page_size, progress };
}
