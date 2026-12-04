import { loadAudit, loadCurve, loadSearch, published, witnessLink } from "./catalogue-source.mjs";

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
byId("published-certificates").hidden = !published;
byId("snapshot-provenance").hidden = !published;
byId("refresh").hidden = published;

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
    const data = await loadSearch(params);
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

function valueList(values) {
  const list = element("dl", undefined, "checked-values");
  for (const value of values) {
    const cell = element("dd");
    if (value.preview) {
      const disclosure = element("details");
      const summary = element("summary");
      summary.append(element("code", value.preview));
      disclosure.append(summary, element("code", value.text, "expanded-value"));
      cell.append(disclosure);
    } else cell.append(element("code", value.text));
    list.append(element("dt", value.label), cell);
  }
  return list;
}

function knowlRow(row, proofBoxes, startAudit) {
  const article = element("article", undefined, "knowl");
  article.dataset.knowl = row.knowl;
  const heading = element("div", undefined, "knowl-title");
  heading.append(element("code", row.knowl), badge(row.status));
  article.append(heading);
  if (row.reason) article.append(element("p", row.reason));
  if (row.values?.length) article.append(valueList(row.values));
  if (row.precision?.length) {
    const precision = element("details", undefined, "knowl-disclosure");
    precision.append(element("summary", "Analytic rank precision and bounds"), valueList(row.precision),
      element("p", "Lean checked that the enclosure excludes zero."));
    article.append(precision);
  }
  if (row.status === "verified") {
    const proof = element("details", undefined, "knowl-disclosure");
    const body = element("div");
    if (published) body.textContent = "Loading the saved proof audit…";
    else body.append(button("Audit in Lean", startAudit));
    proofBoxes.set(row.knowl, body);
    proof.append(element("summary", "Axioms, hypotheses and Lean statement"), body);
    article.append(proof);
  }
  return article;
}

function auditList(title, values, formatValue) {
  const block = element("div", undefined, "audit-list");
  block.append(element("h4", title));
  if (values.length) {
    const list = element("ul");
    for (const value of values) {
      const item = element("li");
      item.append(formatValue(value));
      list.append(item);
    }
    block.append(list);
  } else block.append(element("p", "None"));
  return block;
}

function showAuditedProofs(box, audit, proofBoxes) {
  const projectAxioms = deps => deps.filter(name => !audit.kernel_axioms.includes(name));
  const code = name => element("code", name);
  const named = Object.entries(audit.named_theorems);
  const proofs = Object.entries(audit.proofs);
  const project = [...new Set(projectAxioms([
    ...audit.certificate_axioms, ...proofs.flatMap(([, proof]) => proof.axioms),
  ]))].sort();
  const kernel = [...new Set([
    ...audit.certificate_axioms, ...named.flatMap(([, deps]) => deps),
    ...proofs.flatMap(([, proof]) => proof.axioms),
  ].filter(name => audit.kernel_axioms.includes(name)))].sort();

  const summary = element("div", undefined, "audit-results");
  summary.append(element("p", `Lean audited ${proofs.length} typed proof statements.`),
    auditList("Project axioms in the typed proofs and certificate", project, code));
  const legacy = named.filter(([, deps]) => projectAxioms(deps).length);
  if (named.length) {
    summary.append(auditList("Project axioms in exported theorems", legacy, ([name, deps]) =>
      code(projectAxioms(deps).join(", ") + " · " + name.replace(/^BrowserCurve\./, ""))));
  }
  summary.append(auditList("Lean foundation axioms used", kernel, code));
  const rank = audit.proofs["ec.q.analytic_rank"];
  if (rank?.hypotheses.some(hypothesis => hypothesis.includes("ArithmeticModularRealization"))) {
    summary.append(element("p", "The typed analytic-rank proof takes an explicit arithmetic modular realization."));
  }
  summary.append(element("p", "Open any verified result below for its Lean statement and dependencies."));
  for (const [knowl, body] of proofBoxes) {
    const proof = audit.proofs[knowl];
    if (!proof) {
      body.replaceChildren(element("p", "This route has no individual proof audit."));
      continue;
    }
    body.replaceChildren(auditList("Project axioms in the typed proof", projectAxioms(proof.axioms), code),
      auditList("Lean foundation axioms in the typed proof", proof.axioms.filter(name => audit.kernel_axioms.includes(name)), code),
      auditList("Explicit hypotheses", proof.hypotheses, code));
    const theorem = audit.knowl_theorems?.[knowl];
    if (theorem) {
      body.append(auditList("Exported theorem " + theorem.replace(/^BrowserCurve\./, ""), audit.named_theorems[theorem], code));
    }
    body.append(element("pre", proof.statement));
  }
  box.replaceChildren(summary);
}

const auditProgress = {
  queued: "Audit queued. It will start as soon as the previous audit finishes.",
  waiting: "Waiting for the verifier’s Lake build lock.",
  preparing: "Checking the verifier revision and preparing Lean.",
  checking: "Lean is replaying this witness and collecting axioms.",
};

async function showAudit(label, box, proofBoxes, start = false) {
  clearTimeout(poll);
  if (!box.isConnected) return;
  if (start) box.textContent = "Requesting the Lean audit…";
  const retry = () => showAudit(label, box, proofBoxes, true);
  try {
    const report = await loadAudit(label, start);
    if (selected !== label || !box.isConnected) return;
    if (report.status === "complete") showAuditedProofs(box, report.audit, proofBoxes);
    else if (published && report.status === "partial") {
      showAuditedProofs(box, report.audit, proofBoxes);
      box.prepend(element("p", "The generator proofs await a new Lean audit."));
    }
    else if (published) {
      const message = {
        missing: "No proof audit was saved for this witness.",
        unavailable: "This snapshot has no verified result to audit for this curve.",
        error: "The saved Lean audit did not complete.",
      }[report.status];
      box.textContent = message;
      for (const body of proofBoxes.values()) body.textContent = message;
    } else if (report.status === "unavailable") box.textContent = "An audit is available after a knowl verifies.";
    else if (auditProgress[report.status]) {
      const message = auditProgress[report.status];
      if (box.textContent !== message) box.textContent = message;
      for (const body of proofBoxes.values()) {
        if (body.textContent !== message) body.replaceChildren(element("p", message));
      }
      poll = setTimeout(() => showAudit(label, box, proofBoxes), 1000);
    } else if (report.status === "error") {
      const diagnostic = element("details");
      diagnostic.append(element("summary", "Lean audit error"), element("pre", report.message));
      box.replaceChildren(diagnostic, button("Retry Lean audit", retry));
      for (const body of proofBoxes.values()) body.replaceChildren(link("See the Lean audit error", "#assumptions"));
    } else {
      box.replaceChildren(element("p", "Replay this witness to see the axioms and explicit hypotheses of its proofs."),
        button("Audit in Lean", retry, "primary"));
    }
  } catch (error) {
    if (!box.isConnected) return;
    box.replaceChildren(element("p", error.message));
    if (published) {
      for (const body of proofBoxes.values()) body.textContent = error.message;
    } else box.append(button("Retry Lean audit", retry));
  }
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
    const curve = await loadCurve(label);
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
        link("View exact witness", witnessLink(label)));
    } else witness.append(element("p", "Awaiting generation."));
    const checked = element("section", undefined, "detail-section");
    const proofBoxes = new Map();
    const box = element("div", undefined, "audit-summary");
    const startAudit = () => showAudit(label, box, proofBoxes, true);
    const attempted = curve.knowls.filter(row => row.status !== "not_attempted");
    const omitted = curve.knowls.filter(row => row.status === "not_attempted");
    checked.append(element("h3", "Lean verification"));
    if (curve.command_error) checked.append(element("pre", curve.command_error));
    if (!curve.knowls.length) checked.append(element("p", "Awaiting Lean replay."));
    const priority = ["ec.q.analytic_rank", "ec.special_value", "ec.q.conductor", "ec.discriminant", "ec.j_invariant", "ec.root_number"];
    for (const knowl of priority) {
      const index = attempted.findIndex(row => row.knowl === knowl && row.status === "verified");
      if (index >= 0) checked.append(knowlRow(attempted.splice(index, 1)[0], proofBoxes, startAudit));
    }
    for (const row of attempted) checked.append(knowlRow(row, proofBoxes, startAudit));
    if (omitted.length) {
      const disclosure = element("details");
      disclosure.append(element("summary", `${omitted.length} omitted checks`),
        ...omitted.map(row => knowlRow(row, proofBoxes, startAudit)));
      checked.append(disclosure);
    }
    const audit = element("section", undefined, "detail-section");
    audit.id = "assumptions";
    box.setAttribute("role", "status");
    audit.append(element("h3", "Axioms and proof hypotheses"), box);
    detail.replaceChildren(head, summary, equation, witness, audit, checked);
    if (focus) heading.focus();
    else if (location.hash === "#assumptions") audit.scrollIntoView({ block: "start" });
    showAudit(label, box, proofBoxes);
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
