"use strict";
const $ = s => document.querySelector(s);
const canvas = $("#canvas"), inspector = $("#details");
// The three checkouts can define the same Lean name differently.
const editions = [
  {audit:MAIN_GRAPH, data:MAIN_DATA},
  {audit:REDUCTION_GRAPH, data:REDUCTION_DATA},
  {audit:ZC_GRAPH, data:ZC_DATA}
];
const scope = new Map(editions.flatMap(e=>Object.keys(e.audit.routes).map(k=>[k,e])));
let AUDIT=MAIN_GRAPH, DATA=MAIN_DATA;
let choice = "direct", A = {...AUDIT,...AUDIT.routes.direct}, ROOT = A.root;
const routePrefix = () => choice === "direct" ? "#" : "#" + choice + "/";
const escapeHTML = text => String(text).replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const fmt = n => n.toLocaleString("en-US");
const labels = {verified:"Verified theorem",definition:"Definition",hypothesis:"Explicit hypothesis",
  standard:"Standard axiom",extra:"Additional axiom",conditional:"Uses extra axioms",sorry:"Depends on sorry"};
const palette = {verified:["#0b7659","#a6c8ba","#f8fffb"],definition:["#436b9b","#b1c5dd","#f6faff"],
  hypothesis:["#95580e","#dab273","#fff5dd"],standard:["#7151a2","#b9a8d8","#f6f1ff"],
  sorry:["#ac2840","#dc8296","#ffedf0"],extra:["#ad4816","#db995a","#fff1db"],conditional:["#ad4816","#db995a","#fff1db"]};
let nodes, viz, all, mainPaths, mode, focus, selected, target, page = 0, filter = "all";
const PAGE = 6;
const badge = row => row.status === "definition" ? row.kind : labels[row.status];
const byPriority = n => (nodes.get(n).project ? 0 : 4) + (nodes.get(n).kind === "theorem" ? 0 : 2)
  + (n.startsWith("_private.") || n.includes("._") ? 1 : 0);
const rank = (a,b) => byPriority(a)-byPriority(b) || a.localeCompare(b);
const short = row => A.proofLabels[row.name] || row.display.replace(/^(ZFF|ZF|ZCNF)\./,"");
const hypothesisText = h => `${h.name} : ${h.type}`;
const route = (view, n = ROOT, dest = "") => {
  const hash = routePrefix() + view + (n === ROOT && !dest ? "" : "/" + encodeURIComponent(n)) +
    (dest ? "/" + encodeURIComponent(dest) : "");
  if(location.hash === hash) loadView();
  else location.hash = hash;
};

function tree(n) {
  const parents = new Map([[n,null]]), pending = [n];
  for(let i=0; i<pending.length; ++i) {
    const k = pending[i];
    for(const dep of nodes.get(k).deps) if(!parents.has(dep)) {
      parents.set(dep,k);
      pending.push(dep);
    }
  }
  return parents;
}

function paths(n, ends) {
  const parents = n === ROOT ? mainPaths : tree(n), seen = new Set(), pairs = [];
  for(let k of ends) {
    while(parents.get(k) && !seen.has(k)) {
      seen.add(k);
      pairs.push([parents.get(k),k]);
      k = parents.get(k);
    }
  }
  return pairs;
}

function edgeLabels(a,b) {
  const r = nodes.get(a);
  const kinds = [];
  if(r.typeDeps.includes(b)) kinds.push("type");
  if(r.valueDeps.includes(b)) kinds.push(r.kind === "theorem" ? "proof" : "value");
  if(r.extraDeps.includes(b)) kinds.push("structure");
  return kinds.join(" + ");
}

function layout() {
  const model = new Map([[focus,nodes.get(focus)]]);
  const local = ["deps","users"].includes(mode);
  let pairs = [], text = "";
  $("#filter").hidden = !local;
  $("#pager").hidden = true;
  $("nav").querySelectorAll("button").forEach(b => {
    b.classList.toggle("on", b.dataset.mode === mode);
    b.setAttribute("aria-pressed",b.dataset.mode === mode);
  });
  if(mode === "overview") {
    pairs = [...A.overview];
    text = "Arrows point to dependencies. Select a numbered arrow to see each step.";
  } else if(mode === "foundation") {
    pairs = focus===ROOT ? [...A.foundations] : paths(focus, nodes.get(focus).axioms);
    text = "One shortest path to each axiom";
  } else if(mode === "path") {
    pairs = paths(focus, [target]);
    text = `${pairs.length} direct step${pairs.length===1?"":"s"} to ${nodes.get(target).display}`;
  } else {
    let neighbors = mode === "deps" ? nodes.get(focus).deps : nodes.get(focus).users;
    neighbors = neighbors.filter(n => {
      if(filter==="all") return true;
      if(filter==="theorems") return nodes.get(n).kind === "theorem";
      const [a,b] = mode==="deps" ? [focus,n] : [n,focus];
      return nodes.get(a)[filter+"Deps"].includes(b);
    }).sort(rank);
    const count = neighbors.length, start = PAGE * page;
    text = `${fmt(count)} ${mode==="deps" ? "dependencies" : "dependents"}`;
    if(count === 1) text = mode==="deps" ? "1 dependency" : "1 dependent";
    $("#pager").hidden = count<=PAGE;
    $("#page").textContent = `${start+1}–${Math.min(start+PAGE,count)}`;
    $("#prev").disabled = page===0;
    $("#next").disabled = start+PAGE>=count;
    pairs = neighbors.slice(start,start+PAGE).map(n => mode==="deps" ? [focus,n] : [n,focus]);
  }
  for(const [a,b] of pairs) {
    model.set(a,nodes.get(a)); model.set(b,nodes.get(b));
  }
  if(["overview","foundation"].includes(mode)) {
    nodes.get(focus).hypotheses.forEach((h,i) => {
      const key = `?hyp${i}`;
      model.set(key,{name:key,display:hypothesisText(h),status:"hypothesis",kind:"hypothesis",
                     source:nodes.get(focus).source, type:h.type, binder:h.name});
      pairs.push([focus,key]);
    });
    if(mode==="foundation" && !pairs.length) text = "No axioms or explicit hypotheses";
  }
  const result = $("#result");
  result.hidden = focus !== ROOT || !["overview","foundation"].includes(mode);
  result.textContent = result.hidden ? "" : A.statement;
  $("#context").textContent = text;
  $("#context").title = text;
  const keys = [...model.keys()], id = k => "n" + keys.indexOf(k);
  const dir = local ? "LR" : "TB";
  const dot = [`digraph { graph [rankdir=${dir}, bgcolor="transparent", pad=.1, nodesep=.29, ranksep=.48, ordering=out]`,
    'node [shape=box, fixedsize=true, label="", height=.79, width=2.47]',
    'edge [arrowsize=.68, penwidth=1.25, color="#7c9397",fontname="Arial",fontsize=10,fontcolor="#47616c"]'];
  for(const k of keys) {
    dot.push(`${id(k)} [id="${id(k)}"]`);
  }
  for(const [i,[a,b]] of pairs.entries()) {
    const length = mode==="overview" && A.lengths[a]?.[b];
    const label = model.get(b).type ? "assumes" : length>1 ? length+" steps" : edgeLabels(a,b);
    const dashed = label==="assumes" || label==="type" || length>1;
    dot.push(`${id(a)} -> ${id(b)} [id="e${i}", label=" ${label} ", style=${dashed?"dashed":"solid"}]`);
  }
  dot.push("}");
  const svg = viz.renderSVGElement(dot.join("\n"));
  svg.setAttribute("role","group");
  svg.setAttribute("aria-label",text);
  // Preserve Graphviz's routing and positions. Use SVG text nodes for Lean names.
  for(const k of keys) drawNode(svg.querySelector("#"+id(k)), model.get(k));
  if(mode==="overview") pairs.forEach(([a,b],i)=>{
    if(!(A.lengths[a]?.[b]>1)) return;
    const g=svg.querySelector("#e"+i);
    const tip="Show the shortest path from "+a+" to "+b;
    g.classList.add("trace");
    g.setAttribute("role","button");g.setAttribute("tabindex",0);g.setAttribute("aria-label",tip);
    g.querySelector("title").textContent=tip;
    const line=g.querySelector("path").cloneNode(true);
    line.setAttribute("stroke","transparent");line.setAttribute("stroke-width",12);
    line.setAttribute("pointer-events","stroke");line.setAttribute("stroke-dasharray","none");
    g.append(line);
    g.onclick=()=>{if(!dragged)route("path",a,b);};
    g.onkeydown=e=>{if(["Enter"," "].includes(e.key)){e.preventDefault();route("path",a,b);}};
  });
  canvas.replaceChildren(svg);
  fit();
}

function svgElement(name,attrs,label) {
  const el = document.createElementNS("http://www.w3.org/2000/svg", name);
  for(const [k,v] of Object.entries(attrs)) el.setAttribute(k,v);
  if(label!==undefined) el.textContent = label;
  return el;
}

function drawNode(g,row) {
  const points = [...g.querySelector("polygon").points];
  const x = Math.min(...points.map(p=>p.x)), y = Math.min(...points.map(p=>p.y));
  const w = Math.max(...points.map(p=>p.x))-x, h = Math.max(...points.map(p=>p.y))-y;
  g.replaceChildren();
  g.setAttribute("transform", `translate(${x} ${y})`);
  g.setAttribute("tabindex",0); g.setAttribute("role","button");
  const conclusion = row.name===ROOT && focus===ROOT;
  const titleText = conclusion ? `${A.statement} · ${row.display}` : row.display;
  g.setAttribute("aria-label",`${titleText} · ${badge(row)}`);
  g.dataset.key=row.name;
  const [color,border,bg] = palette[row.status];
  const box = svgElement("rect",{width:w,height:h,rx:9,class:"box"});
  const title = svgElement("title",{},titleText);
  const dot = svgElement("circle",{cx:14,cy:16,r:3});
  const tag = svgElement("text",{x:22,y:19,"font-family":"Arial, sans-serif","font-size":8.6,
    "font-weight":"bold","letter-spacing":.85},(conclusion ? "Conclusion" :
      row.status === "verified" ? "Theorem" : badge(row)).toUpperCase());
  const named = Boolean(A.proofLabels[row.name]);
  let name = conclusion ? A.conclusionLabel : short(row);
  if(row.type) name = `${row.binder} · ${row.type}`;
  if(!named && name.length>28) name = name.slice(0,10)+"…"+name.slice(-16);
  const text = svgElement("text",{x:11,y:40,
    "font-family":named ? "Arial, sans-serif" : "Consolas, Liberation Mono, monospace",
    "font-size":named ? Math.min(conclusion ? 15 : 13.4,283/name.length) : Math.min(13,244/name.length),"font-weight":600},name);
  g.append(title,box,dot,tag,text);
  const link = svgElement("a",{href:row.source,target:"_blank",rel:"noopener","aria-label":"Open source for "+row.display});
  link.append(svgElement("title",{},"Open Lean source on GitHub"),svgElement("rect",{x:w-28,y:2,width:26,height:26,fill:"transparent"}),
              svgElement("path",{d:`M${w-20} 19 l7 -7 m-7 0 h7 v7`,fill:"none",stroke:"currentColor","stroke-width":1.4}));
  link.onclick = event=>event.stopPropagation();
  if(row.source) g.append(link);
  g.repaint = () => {
    const active = selected === row.name;
    box.setAttribute("fill",active ? "#173e3c" : bg);
    box.setAttribute("stroke",active ? "#173e3c" : border);
    box.setAttribute("stroke-width",active ? "1.7":"1.2");
    for(const el of [dot,tag]) el.setAttribute("fill",active?"#9ce7c9":color);
    text.setAttribute("fill",active ? "white":"#163039");
    link.style.color=active?"white":color;
  };
  g.repaint();
  g.onclick = () => {
    if(dragged) return;
    selected = row.name;
    canvas.querySelectorAll(".node").forEach(el=>el.repaint());
    inspect(row);
  };
  g.ondblclick = e => { if(!row.type && !e.target.closest("a")) route("deps",row.name); };
  g.onkeydown = e => { if(e.target===g && ["Enter"," "].includes(e.key)){e.preventDefault(); dragged=false; g.onclick();} };
}


function sourceLink(row) {
  if(!row.source) return "";
  const file = row.module.split(".").at(-1)+".lean";
  return `<a class="source" href="${escapeHTML(row.source)}" target="_blank" rel="noopener">${escapeHTML(file)}${row.line?":"+row.line:""} <span class="external">↗</span></a>`;
}

function inspect(row) {
  const n = row.name;
  const e = escapeHTML;
  const badgeHTML = `<span class="badge ${row.status}">${e(badge(row))}</span>`;
  inspector.scrollTop = 0;
  if(row.type) {
    const premise = `<p>This premise is supplied by the caller of <code>${e(nodes.get(focus).display)}</code>.</p>
         <pre>${e(row.type)}</pre>`;
    inspector.innerHTML = `${badgeHTML}<h1>${e(row.binder)}</h1>
      ${premise}<p>${sourceLink(nodes.get(focus))}</p>
      <div class="actions"><button id="back">Inspect theorem</button></div>`;
    $("#back").onclick = ()=>route(mode,focus,target);
    return;
  }
  const origin = A.notes[n] ? `<p class="summary">${e(A.notes[n])}</p>` : "";
  const traceButton = n!==ROOT && mainPaths.has(n) ? `<button data-action="trace">Trace from ${e(A.conclusionLabel)}</button>`:"";
  const section = (label, count, body) => `<section class="panel"><h3>${label} <span>${count}</span></h3>${body}</section>`;
  const rowButton = (k,tag,action,style="") => `<button class="row ${style}" data-action="${action}" data-name="${e(k)}"><span>${e(nodes.get(k).display)}</span><small>${e(tag)} →</small></button>`;
  let html = `${badgeHTML}<h1>${e(row.display).replaceAll(".", ".<wbr>")}</h1>${sourceLink(row)}${origin}
    ${row.name!==row.display?`<details><summary>Kernel name</summary><pre>${e(row.name)}</pre></details>`:""}
    <div class="actions"><button data-action="deps">Dependencies · ${fmt(row.deps.length)}</button>
    <button data-action="users">Used by · ${fmt(row.users.length)}</button>${traceButton}</div>`;
  if(row.hypotheses.length) {
    html += section("Explicit hypotheses",row.hypotheses.length,
      row.hypotheses.map(h=>`<div class="arg">${e(hypothesisText(h))}</div>`).join(""));
  }
  if(n===ROOT) html += section("Proof milestones",A.milestones.length,
    A.milestones.map(k=>rowButton(k,"Trace","path")).join(""));
  if(row.kind!=="axiom") {
    html += section("Axiom dependencies",row.axioms.length,
      row.axioms.map(a=>rowButton(a,"Trace","path",nodes.get(a).status)).join("") ||
      "<p>No axioms in the dependency closure.</p>");
  }
  if(row.project && row.cachedAxioms.slice().sort().join()!==row.axioms.join())
    html += `<p>The imported cache lists ${row.cachedAxioms.length} axioms. Tracing the full declaration graph gives ${row.axioms.length}.</p>`;
  const signature = `<pre>${e(row.signature)}</pre>`;
  html += section("Lean type","",signature);
  const list = (label, keys) => keys.length ? `<details><summary>${label} · ${fmt(keys.length)}</summary>
      <div class="list">${[...keys].sort(rank).map(k=>rowButton(k,nodes.get(k).kind,"deps")).join("")}</div></details>`:"";
  if(row.deps.length) html += section("Direct references","",list("Type",row.typeDeps)+
    list(row.kind==="theorem"?"Proof term":"Value",row.valueDeps)+list("Structural",row.extraDeps));
  inspector.innerHTML=html;
  inspector.querySelectorAll("[data-action]").forEach(b=>b.onclick=()=>{
    const act = b.dataset.action;
    if(act==="trace") route("path",ROOT,n);
    else if(act==="path") route("path",n,b.dataset.name);
    else route(act,b.dataset.name || n);
  });
}

function loadView() {
  let parts;
  try {parts = location.hash.slice(1).split("/").map(decodeURIComponent);}
  catch {parts = [];}
  choice = scope.has(parts[0]) ? parts.shift() : "direct";
  const edition=scope.get(choice);
  nodes=edition.nodes; all=edition.all; AUDIT=edition.audit; DATA=edition.data;
  $("#search").placeholder = "Search "+AUDIT.branch;
  $("#results").hidden = true;
  $("#search").value = "";
  A = {...AUDIT,...AUDIT.routes[choice]};
  ROOT = A.root;
  mainPaths = tree(ROOT);
  if(mainPaths.size!==A.reachable) throw Error("Incorrect root closure");
  $("#route").value=choice;
  $("#github").href=`https://github.com/${A.repo}/tree/${A.sha}`;
  document.title=A.title+" · ZF_F proof explorer";
  [mode,focus,target] = parts;
  if(!nodes.has(focus)) focus=ROOT;
  if(!["deps","users","foundation","path"].includes(mode) ||
    (mode==="path" && (!nodes.has(target)||!tree(focus).has(target)))) {
    mode="overview"; focus=ROOT;
  }
  selected = mode==="path" ? target : focus;
  page=0; filter="all"; $("#filter").value=filter;
  layout();
  inspect(nodes.get(selected));
}

function showInfo(audit) {
  const inmodal = $("#modal article");
  const stat = (label,n) => `<div class="row">${label}<b>${fmt(n)}</b></div>`;
  inmodal.innerHTML = audit ? `<h2>Graph audit</h2>
    <p>Lean 4.36.0 checked ${A.modules} modules on <code>${escapeHTML(A.branch)}</code>. A separate Lean export matched the references in every type, proof, value and structural rule in this graph.</p>
    <h3>${escapeHTML(A.title)}</h3>
    ${stat("Reachable declarations including the root",A.reachable)}
    ${stat("Reachable project declarations",A.reachableProject)}
    ${stat("Reachable theorems including libraries",A.reachableTheorems)}
    <h3>Selected branch</h3>
    ${stat("Safe project declarations",A.project)}
    ${stat("Project theorem constants",A.theorems)}
    ${stat("Declarations including library dependencies",A.total)}
    ${stat("Distinct dependency pairs",A.edges)}
    ${stat("Project axiom sets cross-checked",A.export.verifiedAxiomSets)}
    ${stat("Declarations depending on sorry",A.statuses.sorry||0)}
    ${stat("Additional axioms",A.statuses.extra||0)}
    <p>The only axioms reached are <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The object theories have separate axiom definitions.</p>
    <p>For ${A.export.cachedAxiomDifferences.length} declarations, the imported axiom cache differs from full traversal. The graph uses the recomputed sets verified against the export. See the audit JSON for their names.</p>
    <p>Private and compiler-generated declarations are included. Unsafe and partial declarations are excluded from the project roots. The graph checks supplement the repository’s proof audits.</p>
    <p><a href="https://github.com/${A.repo}/tree/${A.sha}" target="_blank" rel="noopener">${escapeHTML(A.branch)} · ${A.sha.slice(0,8)} ↗</a></p>
    <p><a id="jsonlink" download="audit.json">Audit JSON ↓</a><a id="datalink" download="graph.ndjson.gz">Graph data ↓</a></p>` :
    `<h2>Reading the graph</h2>
    <p>Follow an arrow from a declaration to something it uses. The overview shows selected theorems. Click a numbered arrow to see a shortest chain of direct references. Another path may exist.</p>
    <p>Select a node to inspect its type. Double-click it to open its dependencies. Use ↗ to open the Lean source. Generated names without line information link to their defining module.</p>
    <p>Dependencies and Used by show direct references, grouped six at a time. Labels distinguish types, proofs, values and structural rules. An “assumes” arrow shows a local premise.</p>
    <p>Foundations traces one shortest path to each Lean axiom. A theorem’s local premises can be discharged by other theorems. The ZC proof encodes the object theory separately.</p>
    <p>Drag to pan, scroll to zoom, and click the percentage to fit. Press / to search the selected branch and its library dependencies. The three branches have separate environments.</p>
    <p>Adapted from the <a href="https://github.com/zaljohar/TTT" target="_blank" rel="noopener">TTT</a> and <a href="https://github.com/zaljohar/HANSON-PROOF" target="_blank" rel="noopener">Hanson proof explorer</a> with <a href="https://viz-js.com/" target="_blank" rel="noopener">Viz.js and Graphviz</a>.</p>`;
  if(audit) {
    $("#jsonlink").href=URL.createObjectURL(new Blob([JSON.stringify(AUDIT,null,2)],{type:"application/json"}));
    $("#datalink").href=URL.createObjectURL(new Blob([Uint8Array.from(atob(DATA),c=>c.charCodeAt(0))],{type:"application/gzip"}));
    $("#modal").onclose=()=>{for(const a of inmodal.querySelectorAll("a[download]")) URL.revokeObjectURL(a.href);};
  }
  if(location.protocol!=="file:") inmodal.insertAdjacentHTML("beforeend",`<p><a href="${choice}-foundations.svg" target="_blank">Foundation SVG ↗</a><a href="${choice}-foundations.dot" download>DOT ↓</a><a href="https://github.com/zaljohar/ZF_F/archive/refs/heads/gh-pages.zip">Offline ZIP ↓</a></p>`);
  $("#modal").showModal();
}

let dx=0,dy=0,zoom=1,baseZoom=1,dragged=false;
function transform() {
  const svg = canvas.querySelector("svg");
  if(!svg) return;
  svg.style.transform=`translate(${dx}px,${dy}px) scale(${zoom})`;
  $("#fit").textContent = Math.round(zoom/baseZoom*100)+"%";
}
function fit() {
  const svg = canvas.querySelector("svg");
  if(!svg) return;
  const {width,height} = svg.viewBox.baseVal;
  svg.setAttribute("width",width); svg.setAttribute("height",height);
  baseZoom = zoom = Math.min((canvas.clientWidth-26)/width,(canvas.clientHeight-20)/height,1.65);
  dx = (canvas.clientWidth-zoom*width)/2;
  dy = (canvas.clientHeight-zoom*height)/2;
  transform();
}
function scaleBy(factor,x=canvas.clientWidth/2,y=canvas.clientHeight/2) {
  const next = Math.min(Math.max(zoom*factor,.35*baseZoom),Math.max(3.5,baseZoom*5));
  dx=x-(x-dx)*next/zoom; dy=y-(y-dy)*next/zoom;
  zoom=next; transform();
}
function installControls() {
  const picker=$("#route");
  for(const {audit} of editions) {
    const group=document.createElement("optgroup");
    group.label=audit.branch;
    for(const [k,r] of Object.entries(audit.routes)) group.append(new Option(r.title,k));
    picker.append(group);
  }
  picker.onchange=()=>{choice=picker.value;route("overview");};
  const input = $("#search"), results = $("#results");
  let match = [], current=0;
  function hide(){results.hidden=true;}
  function choose(n) {
    if(!n) return;
    hide(); input.value=""; input.blur(); route("deps",n);
  }
  function search() {
    const q = input.value.trim().toLowerCase();
    if(q) {
      const score = r => r.key===q ? -20 : r.key.endsWith("."+q) ? -10 :
        r.key.startsWith(q) ? -4 : r.key.includes(q) ? 0 : 8;
      match=all.filter(r=>r.search.includes(q)).sort((a,b)=>score(a)-score(b)||rank(a.name,b.name))
        .slice(0,50).map(r=>r.name);
    } else match=A.targets;
    current=0;
    results.hidden=false;
    results.innerHTML=`<p>${q ? match.length===50 ? "First 50 matches" : match.length+" matches" : "Featured declarations"}</p>`;
    match.forEach((n,i)=>{
      const b=document.createElement("button"), r=nodes.get(n);
      b.classList.toggle("active",i===current);
      b.innerHTML=escapeHTML(r.display)+`<small>${escapeHTML(r.kind+" · "+r.module)}${r.line?":"+r.line:""}</small>`;
      b.title=n;
      b.onclick=()=>choose(n); results.append(b);
    });
    results.scrollTop=0;
  }
  input.oninput=input.onfocus=search;
  input.onkeydown=e=>{
    if(e.key==="Escape"){hide();input.blur();return;}
    if(e.key==="Enter"){choose(match[current]);return;}
    if(!["ArrowDown","ArrowUp"].includes(e.key)||!match.length) return;
    e.preventDefault();
    current=(current+(e.key==="ArrowUp"?-1:1)+match.length)%match.length;
    results.querySelectorAll("button").forEach((b,i)=>b.classList.toggle("active",current===i));
    results.querySelector(".active").scrollIntoView({block:"nearest"});
  };
  document.addEventListener("pointerdown",e=>{if(!$("#finder").contains(e.target))hide();});
  document.addEventListener("focusin",e=>{if(!$("#finder").contains(e.target))hide();});
  document.addEventListener("keydown",e=>{
    if(e.key==="/" && !$("#modal").open && e.target!==input){e.preventDefault();input.focus();}
  });
  document.querySelectorAll("nav button").forEach(b=>b.onclick=()=>{
    const m=b.dataset.mode;
    route(m,m==="overview" ? ROOT : nodes.has(selected) ? selected : focus);
  });
  $("#filter").onchange=e=>{filter=e.target.value;page=0;selected=focus;layout();inspect(nodes.get(focus));};
  const movePage=d=>{page+=d;selected=focus;layout();inspect(nodes.get(focus));};
  $("#next").onclick=()=>movePage(1); $("#prev").onclick=()=>movePage(-1);
  $("#help").onclick=()=>showInfo(false);
  $("#audit").onclick=()=>showInfo(true);
  $("#close").onclick=()=>$("#modal").close();
  $("#fit").onclick=fit;
  $("#minus").onclick=()=>scaleBy(1/1.25);
  $("#plus").onclick=()=>scaleBy(1.25);
  $("#save").onclick=()=>{
    const svg=canvas.querySelector("svg").cloneNode(true);
    svg.removeAttribute("style");
    if(!$("#result").hidden) {
      const {width,height}=svg.viewBox.baseVal;
      svg.setAttribute("viewBox",`0 -34 ${width} ${height+34}`);
      svg.setAttribute("height",height+34);
      svg.append(svgElement("text",{x:width/2,y:-11,"text-anchor":"middle",fill:"#153e38",
        "font-family":"Georgia,serif","font-size":Math.min(16,(width-15)/(A.statement.length*.67)),"font-weight":"bold"},A.statement));
    }
    const a=document.createElement("a");
    a.href=URL.createObjectURL(new Blob([new XMLSerializer().serializeToString(svg)],{type:"image/svg+xml"}));
    a.download="ZF_F-"+choice+"-"+mode+".svg"; a.click();
    setTimeout(()=>URL.revokeObjectURL(a.href),5000);
  };
  let start=null;
  canvas.onpointerdown=e=>{
    dragged=false;
    if(e.button!==0||e.target.closest("a")) return;
    start=[e.clientX-dx,e.clientY-dy];
  };
  canvas.onpointermove=e=>{
    if(!start) return;
    const x=e.clientX-start[0],y=e.clientY-start[1];
    if(!dragged && Math.hypot(x-dx,y-dy)<4) return;
    dragged=true; canvas.setPointerCapture(e.pointerId);
    canvas.classList.add("drag");dx=x;dy=y;transform();
  };
  canvas.onpointerup=canvas.onpointercancel=()=>{start=null;canvas.classList.remove("drag");};
  canvas.addEventListener("wheel",e=>{
    e.preventDefault();
    const rect=canvas.getBoundingClientRect();
    scaleBy(e.deltaY>0?1/1.12:1.12,e.clientX-rect.left,e.clientY-rect.top);
  },{passive:false});
  new ResizeObserver(fit).observe(canvas);
  window.addEventListener("hashchange",loadView);
}

async function prepare(edition) {
  const {audit:A, data:DATA} = edition;
  const bytes=Uint8Array.from(atob(DATA),c=>c.charCodeAt(0));
  const stream=new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
  const raw=await new Response(stream).text();
  const all=raw.trimEnd().split("\n").map(line=>JSON.parse(line));
  const nodes=new Map(all.map(r=>[r.name,r]));
  for(const row of all) {
    row.deps=[...new Set([...row.typeDeps,...row.valueDeps,...row.extraDeps])].sort();
    row.users=[];
    row.key=row.display.toLowerCase();
    row.search=(row.name+" "+row.display+" "+row.module+" "+(A.proofLabels[row.name] || "")).toLowerCase();
    for(const r of Object.values(A.routes)) if(row.name===r.root) row.search+=" "+r.statement.toLowerCase();
  }
  for(const row of all) for(const k of row.deps) nodes.get(k).users.push(row.name);
  if(nodes.size!==A.total) throw Error("Graph count mismatch");
  edition.all=all;
  edition.nodes=nodes;
}

async function init() {
  [viz] = await Promise.all([Viz.instance(), ...editions.map(prepare)]);
  installControls();
  loadView();
}
init().catch(err=>{
  console.error(err);
  $("#context").innerHTML='Unable to load the explorer. <a href="direct-foundations.svg">Open the static source-linked graph</a>';
});

