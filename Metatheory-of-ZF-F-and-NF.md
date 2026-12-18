# What size does the graph proof need?

**An audit of the direct $\mathsf{ZF}_F$ construction and a separate reduction to the finite NF basis**  
18 December 2026

## The distinction that matters

The uploaded proof builds a universe satisfying all of ZF with the additional external relation $F$. The smaller construction in this package aims directly at the membership structure needed for NF. The former proves a consistency sentence for a theory containing ZF. The latter yields a countable model of Extensionality and the five principles of Al-Johar.

| Object | Size in ordinary external cardinal notation | Status |
|---|---:|---|
| Vertex set in the original upload | $\beth_{\omega\cdot2}$ | Calculation from the page recursion |
| Vertex set with finite lists of older neighbours | $\beth_\omega$ | Lean injections in both directions against the palette |
| Entire chosen domain at each finite game depth in the reduced proof | $\beth_\omega$ | Lean theorem `factorSize` |
| Ultraproduct of those domains | $\beth_{\omega+1}$ | Lean theorem `ultraproductSize` |
| Model of the five principles and Extensionality | At most countable | Lean theorem `countableBasis` |
| Entire final $\mathsf{ZF}_F$ model in the original proof | Recodable on a subset of $\mathbb N$ | Lean theorem `nat_subset_model_ZF_F` |
| All hereditarily symmetric names in the original proof, even modulo forced equality at one condition | No injection into any fixed `Type 0` | Lean theorem `HS_quotient_no_small_bound` |

The two exact Lean size theorems give injections both ways. Identifying the palette with $\beth_\omega$ is the elementary set-theoretic calculation below. No assumption about the continuum function is involved.

## 1. The comparison with TTT

In the supplied `TTT-zfc.zip`, `zfc/ZF/EndToEnd.lean` contains a formal first-order result

$$
\mathsf{ZFC}\vdash\operatorname{Con}(\mathsf{NF}).
$$

The bounded derivation uses four iterations of $B\mapsto\bigcup_{n<\omega}\mathcal P^n(B)$ starting at $\omega$. In the intended interpretation the fourth block has cardinal $\beth_{\omega\cdot4}$. The hereditary bound pertains to the designated construction and proof data. The theorem `finite_zfc_con_nf` also extracts the existence of a finite collection of ZFC axioms sufficient for its derivation. Neither result identifies a least metatheory.

The uploaded `ZFF.lean` proves `model_ZF_F : HasModel.{1}` and `con_ZF_F : Con` in Lean. Its logical dependencies are `propext`, `Classical.choice` and `Quot.sound`. Those names do not measure the universe sizes, the amount of set formation, or the strength of a first-order theory in which the argument can be reproduced.

In particular, forgetting $F$ and $S$ leaves a model of ZF. Syntactically, any ZF contradiction would also be a contradiction in $\mathsf{ZF}_F$. Thus
$$
\operatorname{Con}(\mathsf{ZF}_F)\ \Longrightarrow\
\operatorname{Con}(\mathsf{ZF})\ \Longrightarrow\
\operatorname{Con}(\mathsf{ZFC}).
$$
The second implication uses Gödel's formalizable relative consistency argument via the constructible universe. By the second incompleteness theorem, if ZFC is consistent, it cannot prove the unconditional first sentence. This obstruction applies also to any fragment of ZFC. It leaves open a relative proof starting with $\operatorname{Con}(\mathsf{ZF})$. No such relative formalization is claimed here.

## 2. What the full proof uses

`reference/ZFF/Names.lean` defines a name by a constructor with an arbitrary branching type `I : Type`. The aggregate type of names lives in `Type 1`. There is a concrete obstruction to bounding the entire name domain by any one small type.

Fix a condition $p$. For every small type $K$, `checkLabels` provides names indexed by $K$ that remain distinct at $p$. They are hereditarily symmetric. If one could inject all their forced-equality classes into a particular small $X$, take $K=(X\to\mathrm{Prop})$. Composition would inject $\mathcal P(X)$ into $X$, contrary to diagonalization. This is proved in `audit/NameAudit.lean`. In particular, substituting any one of the usual small beth constructions for $X$ cannot give a uniform bound on this intermediate domain.

At the other end of the proof the situation changes. The final strategy builds a sequence of finite lists. Each element of their union admits a code consisting of a stage and an index in that list. `audit/CountableAudit.lean` recodes the resulting entire model on a subset of $\mathbb N$, transporting every field of `Models`, including both pure axiom schemes. This establishes `ZFF.small_model_ZF_F : HasModel.{0}`. Countability is external. The model need not recognize such an enumeration. The proof of this smaller conclusion continues to use the original name construction.

These results do not imply that an inaccessible cardinal is necessary. A semantic interpretation of a Lean universe and the strength required for a specific arithmetic conclusion are separate questions.

## 3. A smaller homogeneous graph

Write $I_0=\mathbb N$ and $I_{i+1}=\mathcal P(I_i)$. The colours are the disjoint union of all tips $(i,t)$, $t\in I_i$, together with countably many positive levels. Thus
$$
\lambda=|\mathrm{Color}|=\sum_{i<\omega}\beth_i+\aleph_0=\beth_\omega .
$$

The first nonempty page in the uploaded graph has size $\lambda$. An original entry includes an arbitrary predicate on the previous page. If that page has infinite size $\mu\ge\lambda$, the next has size $2^\mu$. The union of the birth stages therefore has size $\sup_{j<\omega}\beth_{\omega+j}=\beth_{\omega\cdot2}$.

In the new `ZFF/UniversalGraph.lean` each entry lists only finitely many older neighbours. Merely changing the field would leave a gap in the homogeneity proof. When extending a partial match, a new point must meet every positive adjacency requirement on its matched side. The new invariant keeps these contacts finite for every outstanding point at or above the current stage bound on its side. The forward and reverse extensions preserve the invariant. The required matched vertices can then be installed together on a new page, using distinct labels.

Finite entries admit finite word codes. `ZFF/GraphSize.lean` encodes all vertices in the palette and places a distinct initial vertex over every colour. The original full verification script also passed with this one source file replacement in the full model project. That improvement preserves the full theorem and leaves its large name domain in place.

## 4. Going directly to the NF basis

The smaller proof discards the need to realize the graph inside a universe of pure sets. Its key observation is that the eventual interpretation uses only two definability properties, together with local extensionality and typing.

Let $B$ be the auxiliary membership relation, with distinguished objects $S,P$. We require a nonempty lower sort $S$. Elements of the upper sort $P$ are determined by their $B$-members, all of which lie in $S$. We require the following closures for first-order formulas in $B$ with parameters.

1. Every unary trace on $S$ has a representative in $P$.
2. For $T=S$ or $T=P$, every symmetrized binary trace on $T$ is represented by an unordered graph code.

These are the fields of `SmallNF/Basic.lean`. The auxiliary structure uses separate tags for lower points, upper points, pairs, graph codes and the two distinguished objects. Upper points are precisely the finitely supported subsets of the lower points at this stage. Every parameter has finite support, so the union of the supports of the parameters fixes each formula's truth under the induced automorphisms. This supplies both closures. The proof of graph representation also shows that arbitrary auxiliary elements, when used as graph codes, create no additional tests beyond the supported graphs.

At each depth the two sorts have matching finite game colours. An ultraproduct of the corresponding structures permits arbitrarily many further moves. The strategy is run while closing a countable domain under first-order witnesses, producing an external bijection $j:S\to P$ that transports unordered graph incidence in both directions. Define
$$
x\mathrel{\varepsilon}a\quad\Longleftrightarrow\quad B(x,j(a)).
$$

Diagonal edges transport unary conditions between the two sorts. The representation of an unordered pair is read from the upper point representing its extension. Consequently one can form the union, unordered composition and global intersection relation, including the singleton cases of unordered pairs. The proof also obtains singletons, Sheffer strokes and Extensionality. No separation formula has $j$ as a symbol. The theorem `ZFF.Small.Link.basis` carries out this last deduction without any Lean axioms.

This is precisely the extensional finite basis in [Zuhair Al-Johar, *Short Axiomatization of Stratified Comprehension*, version 4, pp. 1–2](https://arxiv.org/pdf/2009.03185v4). Applying that mathematical implication gives a model of NF. This package ends at `Basis`. It does not import the paper's Lean development or a formalized NF calculus. It uses neither a Boffa construction nor a TTT consistency theorem.

## 5. Accounting for the objects retained

**The two finite-depth sorts and their graph codes.** Each lower point is a finite record together with a tag, so it fits in $\lambda$. The supported-power bijection recodes upper points as records at the next selected index. For binary graphs the useful observation is an equivariant injection of two records into one. The new tag stores the two old tags and whether the second record contains the empty word. Words from the first record are doubled. Nonempty words from the second retain their first letter and double the tail, distinguishing the two contributions by parity. Applying a permutation commutes with this encoding.

A supported graph thus gives a supported unary subset of a record domain. The supported-power bijection applies once for lower graphs. For upper graphs one first identifies upper points with records and applies the next supported-power bijection to the coded subset. All tagged objects fit in the palette. Conversely, a vertex of an allowed colour can retain an arbitrary earlier colour in its tag. Single-vertex records yield the reverse injection, regardless of the cut. This proves the **exact** size of the chosen domains.

**The ultraproduct.** Write $D_i$ for these domains. A section can be coded by its graph on $\mathbb N\times\mathrm{Color}$, which itself fits into $\mathrm{Color}$. Choosing representatives bounds the quotient by $2^\lambda$. For the reverse bound, a predicate on the palette is restricted at coordinate $i$ to all colours on rays $\le i$. This restriction has a code in $\mathcal P(I_i)$ and hence a tip on ray $i+1$. Two different predicates differ at a fixed colour and therefore differ in every coordinate beyond its ray. Every filter used here contains all tails. The classes are distinct. Hence
$$
\left|\prod_iD_i/U\right|=2^\lambda=\beth_{\omega+1}.
$$
This equality holds for the family built here. It does not give a necessary size for every method.

**Hereditary accounting in ordinary set theory.** One can use finite words and tagged tuples throughout. The palette and graph have hereditary size at most $\lambda$. The set of all automorphisms, sets of records, binary relations on a factor, and all boards on a factor each have size at most $2^\lambda$. Each contains objects coded over sets of hereditary size at most $\lambda$. A state uses a natural number and one board per coordinate. There are at most $(2^\lambda)^{\aleph_0}=2^\lambda$ states. Classes of sections are subsets of one common section space of size at most $2^\lambda$. Graphs of the chosen responses, finite parameter lists, satisfaction relations for one countable language and witness functions can all be recorded with at most $2^\lambda$ entries. The final countable model can moreover be coded by a real.

Thus the named data above can be recorded with hereditary size at most $\beth_{\omega+1}$, strictly below $\beth_{\omega+2}$. Allowing any fixed finite number of additional power sets for auxiliary spaces still stays below $\beth_{\omega\cdot2}$. This is an external estimate for these data. It does not include a newly internalized first-order consistency certificate like the one in `TTT-zfc`. It also does not interpret the whole of Lean inside such a hereditary class.

## 6. A route to eliminating Replacement

This section gives a further **mathematical argument**. Only the finite-window lemma and the untruncated graph construction are formalized here. The proposed metatheory is Zermelo set theory with Choice, Infinity and full Separation, denoted by $\mathsf{ZC}$. It has Power Set but omits Replacement. The argument has two separate steps.

### Use only finitely many high-cardinality tips at any one depth

Fix the required depth $n$. The game-colour set is the finite set of types for $4n$ individual moves. Let $m$ be the length of a finite list covering it. Set $N=2^{2^m}+1$. For any triple colouring $f$ define
$$
R(a,b)=\{f(a,b,c):b<c<N\},\qquad
T(a)=\{R(a,b):a<b<N\}.
$$
There are at most $2^{2^m}$ values of $T$. Choose $a<b<N$ with $T(a)=T(b)$. Then $R(a,b)=R(b,c)$ for some $b<c<N$, so $f(a,b,c)=f(b,c,d)$ for some $c<d<N$. This is `audit/FiniteWindow.lean`. The bound is available before choosing the graph.

Now **recompute** the colours using a palette with tips $I_i$ only for $i<N$, keeping every positive height on all rays. There is no need to preserve the old game colours. For the selected indices $a<b<c<d<N$ the necessary tip at $b$ exists, the visible tips at the relevant cuts are unchanged, and the tail matching above $d$ uses only positive heights. The upward neighbour needed for each vertex probe is available. The extension proof works for an arbitrary palette. The finite-depth comparison therefore uses only finitely many iterations of Power Set above $\omega$ for each $n$.

For this step, code vertices as finite labelled trees, or as the finite words used by `vertexWord`. Their well-formedness and finite evaluation are relations on words. Relations, automorphisms, finite supports, permissible records and graph codes are bounded by finitely many further products and power sets. Back-and-forth sequences lie in a fixed space of sequences of partial relations on the vertex set. Choice supplies selectors on these sets. Finite game types can be coded by natural numbers. Induction on $\omega$ with full Separation proves that each requested finite power-set chain exists. It need not produce a set collecting the chains for all $n$.

### Do not collect the varying large domains

Use a countable first-order language with $B,S,P$, the definability schemes above, and a relation $G_k$ for histories of $k$ rounds for every $k\in\mathbb N$. A history records the requested element and its four answers at each round. Its point matches and graph matches are finite lists. The following are ordinary first-order requirements.

* The empty history is good.
* Every $G_k$ history respects the two sorts, equality of paired points and all matched incidences.
* For every good history and every request $x$, there are four answers extending it to a $G_{k+1}$ history. If $x$ is a lower point the first answer gives its mate. If it is upper the second gives its preimage. The remaining two give the forward and backward matches for the graph coded by $x$.

Every finite fragment uses a finite depth. A strategy winning to that depth supplies the good histories. For instance, mark a history good if its recorded matches lie in a valid board winning for the remaining rounds. The extension clause follows from the definition of winning. Only the finitely many schemes in that fragment need to be checked.

A countable Henkin construction now gives a countable model of all the requirements. This construction uses codes for syntax and proofs on $\omega$. It can be performed by Separation on bounded spaces of finite strings and subsets of $\omega$. Consistency follows from finite satisfiability since each proof uses finitely many axioms. Enumerate the countable domain and request every element along a single sequence of good histories. The union of the matches is exactly the external bijection and two-way incidence transport used in Section 4. This explicit extension scheme is essential. Merely having a winning strategy for each separate finite depth in a single structure would not by itself give such a sequence.

This gives a candidate formal reduction to $\mathsf{ZC}$ for the finite basis. To obtain a first-order Lean certificate comparable with `ZF.zfc_proves_con_nf`, the capped construction, the compactness argument, the finite-basis implication and the target proof predicate must all be connected inside the chosen base theory. This file does not claim that certificate. In particular, no lower bound on NF follows from the sizes of the witnesses exhibited here.

