const JSON_TOKEN = /"(?:\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4})|[^"\\\u0000-\u001f])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null|[{}\[\]:,]|[ \t\r\n]+/g;

export function formatWitness(raw) {
  const tokens = raw.match(JSON_TOKEN) || [];
  if (tokens.join("") !== raw) throw new Error("The stored witness could not be formatted.");
  const values = tokens.filter(token => !/^[ \t\r\n]/.test(token));
  const fields = [];
  const lines = [[]];
  let depth = 0;
  const add = (text, kind) => lines.at(-1).push({ text, kind });
  const newline = () => {
    lines.push([]);
    if (depth) add("  ".repeat(depth));
  };
  for (const [index, token] of values.entries()) {
    const next = values[index + 1];
    const previous = values[index - 1];
    switch (token) {
      case "{":
      case "[":
        add(token);
        depth += 1;
        if (next !== "}" && next !== "]") newline();
        break;
      case "}":
      case "]":
        depth -= 1;
        if (previous !== "{" && previous !== "[") newline();
        add(token);
        break;
      case ",":
        add(token);
        newline();
        break;
      case ":":
        add(": ");
        break;
      default:
        if (next === ":") {
          if (depth === 1) fields.push({ name: JSON.parse(token), line: lines.length });
          add(token, "key");
        } else if (token.startsWith('"')) {
          add(token, "string");
        } else if (token === "null" || token === "true" || token === "false") {
          add(token, "literal");
        } else {
          add(token, "number");
        }
    }
  }
  return { fields, lines };
}

const byId = id => document.getElementById(id);

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function renderLines(lines) {
  const display = document.createDocumentFragment();
  for (const [index, tokens] of lines.entries()) {
    const line = element("span", undefined, "code-line");
    line.id = "line-" + (index + 1);
    const number = element("span", String(index + 1), "line-number");
    number.setAttribute("aria-hidden", "true");
    line.append(number);
    for (const { text, kind } of tokens) {
      line.append(kind ? element("span", text, "json-" + kind) : text);
    }
    display.append(line);
  }
  return display;
}

const replayStatus = {
  pending: "Awaiting generation",
  generated: "Awaiting Lean replay",
  checked: "Lean replay complete",
  partial: "Partially checked by Lean",
  rejected: "Rejected by Lean",
  unverified: "Unverified",
};

async function showWitness() {
  const label = location.pathname.split("/")[2];
  byId("label").textContent = label;
  byId("back").textContent = "Back to " + label;
  byId("back").href = "/?q=" + label + "&curve=" + label;
  byId("assumptions").href = byId("back").href + "#assumptions";
  document.title = label + " · Exact witness";
  const api = "/api/curves/" + label;
  const [detailResponse, witnessResponse] = await Promise.all([
    fetch(api), fetch(api + "/witness.json"),
  ]);
  if (!detailResponse.ok) throw new Error("The curve could not be loaded.");
  const curve = await detailResponse.json();
  if (witnessResponse.status === 404 && !curve.witness_sha256) {
    byId("summary").textContent = "No witness has been generated for this curve.";
    return;
  }
  if (!witnessResponse.ok) throw new Error("The stored witness could not be loaded.");

  const bytes = await witnessResponse.arrayBuffer();
  const sha = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
  const checksum = Array.from(sha, byte => byte.toString(16).padStart(2, "0")).join("");
  if (checksum !== curve.witness_sha256) {
    throw new Error("The stored witness does not match its SHA-256. Reload to try again.");
  }
  const original = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
  const { fields, lines } = formatWitness(original);
  const code = byId("code");
  const formatted = renderLines(lines);

  byId("field-list").replaceChildren(...fields.map(({ name, line }) => {
    const item = element("li");
    const link = element("a", name);
    link.href = "#line-" + line;
    item.append(link);
    return item;
  }));
  byId("size").textContent = new Intl.NumberFormat().format(bytes.byteLength) + " bytes";
  byId("sha").textContent = checksum;
  byId("summary").textContent = replayStatus[curve.status] || "Witness stored";

  const download = byId("download");
  download.href = URL.createObjectURL(new Blob([bytes], { type: "application/json" }));
  download.download = label + "-witness.json";

  let raw = true;
  function setView(showRaw) {
    if (showRaw === raw) return;
    if (showRaw) {
      while (code.firstChild) formatted.append(code.firstChild);
      code.textContent = original;
    } else {
      code.replaceChildren(formatted);
    }
    raw = showRaw;
    code.classList.toggle("raw", showRaw);
    code.scrollTo(0, 0);
    byId("raw").setAttribute("aria-pressed", String(showRaw));
    byId("formatted").setAttribute("aria-pressed", String(!showRaw));
    byId("fields").hidden = showRaw || fields.length === 0;
  }
  byId("raw").addEventListener("click", () => setView(true));
  byId("formatted").addEventListener("click", () => setView(false));
  byId("copy").addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(original);
      byId("feedback").textContent = "Copied the exact witness JSON.";
    } catch {
      setView(true);
      code.focus();
      byId("feedback").textContent = "Clipboard access was unavailable. Select and copy the raw JSON.";
    }
  });
  setView(false);
  for (const id of ["workspace", "actions", "integrity"]) byId(id).hidden = false;
  const anchor = document.getElementById(location.hash.slice(1));
  if (anchor && code.contains(anchor)) anchor.scrollIntoView({ block: "nearest" });
}

if (typeof document !== "undefined") {
  showWitness().catch(error => {
    byId("summary").textContent = "Witness unavailable";
    const feedback = byId("feedback");
    feedback.dataset.state = "warning";
    feedback.textContent = error.message;
  });
}
