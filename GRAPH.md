# Why the two graph frames agree at finite depth

For each $n$, **`ZFF.graph_agreement`** in `ZFF/Reduction.lean` finds $a<b<c<d$ and a carrier $X=X(a,h)$ for which

$$
\operatorname{color}_n(D_s(X))
=
\operatorname{color}_n(D_s(P_s(X))).
$$

Here $P_s(Y)$ consists of all finitely supported subsets of $Y$. The frame $D_s(Y)$ has points $Y$ and all finitely supported symmetric binary relations on $Y$, including those with loops. Its incidence test asks whether a relation holds of two points. In Lean the two frames are `Ray.frame a h` and `Ray.nextFrame a h`.

The key step is to encode a supported subset by a record whose vertices can reach **one level farther** along a coloured graph. This turns the two frames into observations of overlapping triples $(a,b,c)$ and $(b,c,d)$. A finite colouring argument then makes the observations equal. The choice of carrier may depend on $n$.

## The graph and its records

Set $I_0=\mathbb N$ and $I_{i+1}=\mathcal P(I_i)$. Ray $i$ has a separate colour for each element of $I_i$ at height zero and a single colour at each positive height. Edges can join only consecutive heights on the same ray.

`UniversalGraph.lean` constructs the graph in stages. At each stage it adds vertices for every colour, every specification of neighbours among earlier vertices subject to compatibility, and every auxiliary label from the naturals or the earlier catalogue. Vertices born together have no mutual edges. This gives fresh realizations of arbitrary compatible finite adjacency tests.

The labels also allow back-and-forth extension **a whole stage at a time**. To match a stage, place its unmatched vertices at a later stage beyond the current bounds, using the source vertices as distinct labels and prescribing adjacency to the previously matched vertices. Alternating directions covers both sides. In particular, finite colour-preserving partial isomorphisms extend to automorphisms. The same argument works with a partial bijection of colours that preserves and reflects compatibility.

Let $G$ be the colour-preserving automorphism group. A support is a finite set of vertices whose pointwise stabilizer preserves the object in question. For a cutoff function $h$, let $V_h$ contain the vertices at heights at least $h(i)$ on ray $i$. Write $h^-(i)=\max(0,h(i)-1)$. The union of $V_h$ with its neighbours is exactly $V_{h^-}$, since every vertex just below the cutoff has a neighbour one level higher.

A point of $X(a,h)$ is a record $(T,L)$ with $T\subseteq I_a$ and $L$ a finite set of finite lists of vertices of $V_h$. Lists may be empty or contain repetitions. The group moves each list entry and fixes the tag $T$. All vertices occurring in $L$ together support the point.

## One supported power

Suppose $a<b$ and $h(i)=0$ exactly when $i\le b$. The theorem `Ray.powerBijection` in `RayMatch.lean` gives a $G$-equivariant bijection

$$
P_s(X(a,h))\ \cong\ X(b,h^-).
$$

It combines two equivariant injections by Cantor–Bernstein.

**From subsets to records.** A supported subset $A$ has a least finite support. Indeed, if a second support omits a vertex $v$ of the first, freshness lets us move $v$ while fixing both the remaining vertices and the second support. For any automorphism fixing the remaining vertices and moving $v$, its image of $v$ and our fresh copy have the same colour and adjacency to the first support. In particular, neither is adjacent to $v$, since equal colours cannot be adjacent. Homogeneity lets us map the fresh copy to that image while fixing the first support. The composite preserves $A$ and agrees with the given automorphism on the first support, so $v$ can be deleted. Vertices outside $V_{h^-}$ can likewise be deleted because they neither occur in a point nor touch its vertices. Thus the shortest supporting lists enumerate the least support in $V_{h^-}$ (`SupportIntersection.lean`, `Enumerations.lean`).

Fix one such list $e$. Describe each point by its tag, list lengths, vertex colours, and equality and adjacency bits among its entries and against $e$. For the unordered family of lists, use a fixed choice function on the set of possible descriptions. This set is unchanged when point and support move together. Equal descriptions over $e$ give points related by an automorphism fixing $e$. The descriptions inject into $I_b$ because the visible height-zero colours come from rays at most $b$, the old tag belongs to $I_{a+1}$, and $I_b$ admits finite sequence coding (`Alphabet.lean`, `RayDiagrams.lean`).

The set of descriptions realized in $A$ is therefore a tag $T_e\subseteq I_b$ that determines $A$ given $e$. Choose a tag from the set of all available $T_e$ and retain **every** shortest list giving that tag. This family is finite and nonempty. A common output supplies a common list for decoding, proving injectivity. Choosing from the invariant set of tags keeps the construction equivariant even when the support has symmetries (`Records.lean`).

**From records to subsets.** For $(T,L)\in X(b,h^-)$ include exactly the following points of $X(a,h)$ in its code (`Lower.lean`, `RayProbes.lean`).

- Include $(I_a,\{z\})$ if some list $t\in L$ has the same length as $z$ and each $z_j$ is adjacent to $t_j$.
- Include $(\varnothing,\{[v]\})$ if $v$ has height-zero colour on ray $b$ indexed by an element of $T$.

The second test recovers $T$. To distinguish two families, take a list $t$ belonging to just one of them. For each entry $t_j$ choose $z_j$ one level higher, adjacent to $t_j$ and to no other vertex occurring in either family. These tests isolate the entire list, including repeated entries. Length alone detects the empty list. The code is supported by the entries of $L$ and commutes with automorphisms.

The resulting bijection transports supported relations in both directions with their supports, giving `Ray.powerTransport`.

## Why adjacent triples suffice

Define $\ell_{b,c}$ and $h$ by the following table (`Cutoffs.lean`).

| Ray $i$ | $i\le b$ | $b<i\le c$ | $c<i\le d$ | $d<i$ |
|---|---|---|---|---|
| $\ell_{b,c}$ (`low`) | 0 | 1 | 2 | 2 |
| $h$ (`highCut`) | 0 | 1 | 2 | 3 |
| $h^-=\ell_{c,d}$ | 0 | 0 | 1 | 2 |

On rays beyond $d$, shift positive heights up by one. On other rays keep all colours fixed. This matches the two enlarged regions for $\ell_{b,c}$ and $h$, carrying their original regions to each other. Back-and-forth gives a vertex matching and hence a point bijection.

The support argument also applies to pairs of records, using both sets of entries together. To transport a supported relation, take a support in the enlarged region and map it across. For any target automorphism fixing its image, conjugate on the support and the entries of the two points being tested. The colour changes cancel. This finite partial isomorphism extends to a source automorphism fixing the support, so the relation has the same value. Reversing the argument gives `Ray.tail_transport` (`Tails.lean`, `SupportedFrames.lean`).

Now colour $(a,b,c)$ by $f(a,b,c)=\operatorname{color}_n(D_s(X(a,\ell_{b,c})))$. The two transports identify the colours in the theorem with $f(a,b,c)$ and $f(b,c,d)$ respectively.

In `Types.lean` the colour is the empty-position game type at depth $4n$. At depth zero the table records passes, point equality, and incidence of each selected relation on each selected pair. Incidence involving a pass is false. Equality of relation codes and comparisons across sorts are omitted. Each further depth adds the two sets of possible extension types, one for a point or pass and one for a relation. Induction gives finitely many types and matching replies in either direction. Four moves allow one ambient object to be considered as a point and a relation code on each side.

Finally, form $H(a,b)=\{f(a,b,c):c>b\}$ and $J(a)=\{H(a,b):b>a\}$. Both ranges are finite. Choose $a<b$ with $J(a)=J(b)$, then $c>b$ with $H(a,b)=H(b,c)$, then $d>c$ with $f(a,b,c)=f(b,c,d)$. This is `ZFF.adjacentTriples` in `Pigeonhole.lean`.

The conclusion is finite game agreement. Realizing these observations inside a pure ZF model and obtaining an external relation $F$ are separate steps after `graph_agreement`.
