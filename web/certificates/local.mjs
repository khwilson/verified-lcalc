const byId = id => document.getElementById(id);
const format = new Intl.NumberFormat();
const form = byId("search");
const detail = byId("curve-detail");
const stateNames = {
  pending: "Awaiting generation", generated: "Awaiting Lean", checked: "Checked",
  partial: "Partially checked", rejected: "Rejected", unverified: "Unverified",
  verified: "Verified", not_attempted: "Omitted", generation_failed: "Generation failed",
  rejected_by_checker: "Rejected by Lean", claim_only: "Reference only",
};
const url = new URL(location.href);
for (const name of ["q", "conductor", "rank", "status"]) {
  form.elements.namedItem(name).value = url.searchParams.get(name) || "";
}
let selected = url.searchParams.get("curve") || "";
let page = 1;
let searchRequest = 0;
let detailRequest = 0;
let poll;

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function link(text, href) {
  const node = element("a", text);
  node.href = href;
  return node;
}

function badge(status, text = stateNames[status] || status) {
  const node = element("span", text, "status");
  node.dataset.status = status;
  return node;
}

function button(text, action, className) {
  const node = element("button", text, className);
  node.type = "button";
  node.addEventListener("click", action);
  return node;
}

async function request(path, options) {
  const response = await fetch(path, options);
  const data = await response.json();
  if (!response.ok) throw new Error(data.error);
  return data;
}

function updateUrl() {
  const updated = new URL(location.href);
  for (const [name, value] of new FormData(form)) {
    if (value) updated.searchParams.set(name, value);
    else updated.searchParams.delete(name);
  }
  if (selected) updated.searchParams.set("curve", selected);
  else updated.searchParams.delete("curve");
  history.replaceState(null, "", updated);
}

function highlightSelection() {
  for (const row of byId("curves").rows) {
    row.setAttribute("aria-selected", String(row.dataset.label === selected));
  }
}

async function search() {
  const id = ++searchRequest;
  const params = new URLSearchParams(new FormData(form));
  params.set("page", page);
  updateUrl();
  const notice = byId("notice");
  notice.textContent = "Loading curves…";
  delete notice.dataset.state;
  try {
    const data = await request(`/api/curves?${params}`);
    if (id !== searchRequest) return;
    const total = Object.values(data.progress).reduce((a, b) => a + b, 0);
    const pending = data.progress.pending || 0;
    byId("total").textContent = format.format(total);
    byId("generated").textContent = format.format(total - pending);
    byId("replayed").textContent = format.format(total - pending - (data.progress.generated || 0));
    const rows = data.curves.map(curve => {
      const row = element("tr");
      row.dataset.label = curve.label;
      const label = element("th");
      label.scope = "row";
      label.append(button(curve.label, () => showCurve(curve.label, true), "curve-button"));
      const status = element("td");
      status.append(badge(curve.status, curve.status === "checked" ? `${curve.verified_count} verified` : undefined));
      row.append(label, element("td", format.format(curve.conductor)),
        element("td", curve.lmfdb_analytic_rank ?? "—"), element("td", curve.certified_rank ?? "—"), status);
      return row;
    });
    byId("curves").replaceChildren(...rows);
    highlightSelection();
    byId("table").hidden = rows.length === 0;
    const first = (page - 1) * data.page_size + 1;
    notice.textContent = rows.length
      ? `${format.format(first)}–${format.format(first + rows.length - 1)} of ${format.format(data.total)} curves`
      : "No curves match these filters.";
    const pages = Math.ceil(data.total / data.page_size);
    byId("pagination").hidden = pages <= 1;
    byId("page").textContent = `Page ${page} of ${pages}`;
    byId("previous").disabled = page <= 1;
    byId("next").disabled = page >= pages;
  } catch (error) {
    if (id !== searchRequest) return;
    notice.textContent = error.message;
    notice.dataset.state = "warning";
  }
}

function knowlRow(row) {
  const article = element("article", undefined, "knowl");
  const heading = element("div", undefined, "knowl-title");
  heading.append(element("code", row.knowl), badge(row.status));
  article.append(heading);
  if (row.reason) article.append(element("p", row.reason));
  return article;
}

function showAuditedProofs(box, audit) {
  const axioms = set => set.filter(name => !audit.kernel_axioms.includes(name));
  const project = axioms(audit.certificate_axioms);
  const summary = element("div", undefined, "audit-summary");
  summary.append(element("p", project.length ? `Typed certificate project axioms: ${project.join(", ")}` : "No project-specific axioms in the typed certificate."));
  const named = Object.entries(audit.named_theorems).filter(([, deps]) => axioms(deps).length);
  if (named.length) {
    const list = element("ul");
    for (const [name, deps] of named) list.append(element("li", `${name.replace(/^BrowserCurve\./, "")}: ${axioms(deps).join(", ")}`));
    summary.append(element("p", "Project axioms used by the exported named theorems"), list);
  }
  const rank = audit.proofs["ec.q.analytic_rank"];
  if (rank?.hypotheses.some(hypothesis => hypothesis.includes("ArithmeticModularRealization"))) {
    summary.append(element("p", "The typed analytic-rank proof takes an explicit arithmetic modular realization."));
  }
  const all = element("details");
  all.append(element("summary", "Theorem statements and explicit hypotheses"));
  for (const [knowl, proof] of Object.entries(audit.proofs)) {
    const article = element("article", undefined, "knowl");
    article.append(element("code", knowl));
    if (proof.hypotheses.length) {
      const list = element("ul");
      for (const hypothesis of proof.hypotheses) list.append(element("li", hypothesis));
      article.append(list);
    }
    article.append(element("pre", proof.statement));
    all.append(article);
  }
  box.replaceChildren(summary, all);
}

async function showAudit(label, box, start = false) {
  clearTimeout(poll);
  if (start) box.textContent = "Requesting the Lean audit…";
  try {
    const report = await request(`/api/curves/${label}/audit`, start ? {method: "POST"} : undefined);
    if (selected !== label || !box.isConnected) return;
    if (report.status === "complete") showAuditedProofs(box, report.audit);
    else if (report.status === "unavailable") box.textContent = "An audit is available after a knowl verifies.";
    else if (report.status === "pending" || report.status === "busy") {
      box.textContent = report.status === "busy" ? "Another curve is being audited first." : "Waiting for Lean to replay and audit this witness…";
      poll = setTimeout(() => showAudit(label, box), 2500);
    } else {
      box.replaceChildren(element("p", report.message || "Replay this witness to inspect its theorem hypotheses and project axioms."),
        button(report.status === "error" ? "Retry Lean audit" : "Audit in Lean", () => showAudit(label, box, true)));
    }
  } catch (error) { box.textContent = error.message; }
}

function closeDetail() {
  ++detailRequest;
  clearTimeout(poll);
  selected = "";
  detail.hidden = true;
  byId("workspace").removeAttribute("data-detail");
  highlightSelection();
  updateUrl();
}

async function showCurve(label, focus = false) {
  const id = ++detailRequest;
  clearTimeout(poll);
  selected = label;
  highlightSelection();
  updateUrl();
  detail.hidden = false;
  byId("workspace").setAttribute("data-detail", "");
  detail.replaceChildren(element("p", `Loading ${label}…`));
  try {
    const curve = await request(`/api/curves/${label}`);
    if (id !== detailRequest) return;
    const heading = element("h2", curve.label);
    heading.tabIndex = -1;
    const head = element("div", undefined, "detail-heading");
    head.append(heading, button("Close", closeDetail));
    const labelMatch = /^(\d+)\.([a-z]+)(\d+)$/.exec(curve.label);
    const sourceLink = link("LMFDB record", `https://www.lmfdb.org/EllipticCurve/Q/${labelMatch[1]}/${labelMatch[2]}/${labelMatch[3]}`);
    const summary = element("p", undefined, "detail-meta");
    summary.append(`Conductor ${format.format(curve.conductor)} · `, badge(curve.status), " · ", sourceLink);
    const equation = element("p", undefined, "detail-meta");
    equation.append("Integral coefficients ", element("code", `[${curve.ainvs.join(", ")}]`));
    const witness = element("section", undefined, "detail-section");
    witness.append(element("h3", "Generated witness"));
    if (curve.witness_fields.length) {
      witness.append(element("p", curve.witness_fields.join(", "), "field-list"),
        link("View exact witness JSON", `/api/curves/${label}/witness.json`));
    } else witness.append(element("p", "Awaiting generation."));
    const checked = element("section", undefined, "detail-section");
    const attempted = curve.knowls.filter(row => row.status !== "not_attempted");
    const omitted = curve.knowls.filter(row => row.status === "not_attempted");
    checked.append(element("h3", "Lean verification"));
    if (curve.command_error) checked.append(element("pre", curve.command_error));
    if (!curve.knowls.length) checked.append(element("p", "Awaiting Lean replay."));
    attempted.forEach(row => checked.append(knowlRow(row)));
    if (omitted.length) {
      const disclosure = element("details");
      disclosure.append(element("summary", `${omitted.length} omitted checks`), ...omitted.map(knowlRow));
      checked.append(disclosure);
    }
    const audit = element("section", undefined, "detail-section");
    const box = element("div", undefined, "audit-summary");
    box.setAttribute("role", "status");
    audit.append(element("h3", "Assumptions"), box);
    detail.replaceChildren(head, summary, equation, witness, audit, checked);
    if (focus) heading.focus();
    showAudit(label, box);
  } catch (error) {
    if (id === detailRequest) detail.textContent = error.message;
  }
}

form.addEventListener("submit", event => { event.preventDefault(); page = 1; search(); });
form.addEventListener("reset", event => {
  event.preventDefault();
  for (const name of ["q", "conductor", "rank", "status"]) form.elements.namedItem(name).value = "";
  page = 1;
  search();
});
byId("refresh").addEventListener("click", () => { search(); if (selected) showCurve(selected); });
byId("previous").addEventListener("click", () => { page--; search(); });
byId("next").addEventListener("click", () => { page++; search(); });
search();
if (selected) showCurve(selected);
