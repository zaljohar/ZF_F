# Realizing the graph comparison inside pure ZF

Let $G$ be the group of colour-preserving graph automorphisms on the vertices $W$. Write $X$ for the graph carrier and $B=P_s(X)$ for its finitely supported subsets. A finite set of vertices supports an object when its pointwise stabilizer preserves that object. Each point of $X$ has a support.

We need one model $M$ of pure ZF and a set $A$ in it. Viewed externally, the points of $A$ should correspond to $X$, and the points of $\mathcal P^M(A)$ to $B$. On each domain, the relations coded by sets $r$ of $M$ through
$$
  R_r(x,y)\quad\Longleftrightarrow\quad M\models\{x,y\}\in r
$$
must be exactly the supported symmetric relations. This includes loops. Different codes may give the same relation. The point correspondences are external, so they need no codes in $M$.

## 1. Why use closed forcing?

A direct encoding by ordinary sets risks revealing distinctions between points that the graph cannot see. To control this, give each point a whole fibre of rows of bits. Permuting the rows in a fibre leaves the point unchanged. This freedom will let us prove that every internal relation has finite support.

We also need to decide many membership tests simultaneously. Let $I$ index the names to be included at the outset. We include points, subsets, pairs and relation codes from the graph data. Take $L$ to be the type of finite binary trees with leaves labelled by $I$ or by natural numbers. Thus $I$, $\mathbb N$ and $L\times L$ all inject into $L$. Put $K=\mathcal P(L)$. A condition is a partial assignment of bits
$$
  p:X\times K\times K\rightharpoonup\{0,1\}
$$
whose domain can be covered by an $L$-indexed list with blanks. A stronger condition extends the assignment. Any compatible family indexed by a type embedding in $L$ has a common extension by union, since pairs of indices can be encoded in $L$. This closure is what will let us build a single condition serving all the tests on a selected family of names. The extra power set in $K$ leaves room for a fresh column by diagonalization.

See `Capacity.lean` and `Fibre.lean`.

## 2. Symmetric names and pure ZF

A lift of $g\in G$ chooses a permutation $\sigma_x$ of $K$ in every fibre. It sends a coordinate $(x,i,\beta)$ to $(gx,\sigma_x i,\beta)$. A name is a well-founded tree with a condition on each edge to a child. A child is active at a condition extending its edge condition. The lift acts on all those conditions. A support for a name consists of finitely many vertices and finitely many row labels $(x,i)$. Every lift fixing these must preserve the name up to forced equality at every condition. Hereditary symmetry requires this property recursively for the children.

A predicate holds densely below $p$ if each extension of $p$ has a further extension satisfying it. Forced membership means dense agreement with an active child. Forced equality means that each active child on either side belongs to the other, at every stronger condition. Formula truth is persistent under strengthening and follows from dense truth. In particular an existential formula requires witnesses densely below the given condition.

`System.zf` in `SymZF.lean` proves all pure ZF axioms at the weakest condition for the hereditarily symmetric names. The quantifiers here range over those names. Three size arguments are especially useful.

* Separation can use the children of the original name as its list of candidates.
* Every subset of a name has a representative coded by a membership table on its children times the set of conditions. These tables give a small list for Power Set.
* For Replacement choose a possible output, when one exists, for each child and each condition. Local uniqueness proves that the list suffices. The predicate defining the unique image has a support even though the individual choices can be arbitrary.

Lean keeps each child index type and the forcing conditions in `Type 0`. The type of all names is in `Type 1`. This construction takes place in Lean's ambient foundations.

## 3. The names to include

Choose pure labels for the columns, fixed under all lifts, with distinct labels forced unequal. In `Check.lean` a new label can be the set of all previously assigned labels, since equality to one of them would force self-membership. The row $(x,i)$ names the columns where its bit is one. Distinct rows are forced distinct because we can assign opposite bits in a common fresh column below any condition. Let $f(x)$ name the set of all rows over $x$. Its support needs only a vertex support for $x$, and every lift of $g$ takes it to $f(gx)$ up to forced equality.

For each $D\in B$, gather the $f(x)$ with $x\in D$ to name $k(D)$. In particular $k(X)$ names $A$. At every condition, membership of $f(x)$ in $k(D)$ is equivalent to $x\in D$. Thus distinct subsets have distinct names up to forced equality. The equivariance of $f$ gives the action $k(D)\mapsto k(gD)$. For both families, form the unordered pair names and gather precisely the pairs belonging to each supported symmetric relation. The indices for $f$, $k$, pairs and relation codes depend only on the original graph data. These are the names selected initially. Individual rows and columns can occur in their construction without being included in the initial list.

See `Copy.lean`, `Family.lean`, `Upper.lean`, `Pairs.lean` and `RelCopy.lean`.

## 4. An ordinary model at one condition

Begin with the listed names. For every finite tuple in the current list and every formula, strengthen to decide the formula and obtain a witness if its existential closure holds. Also require that each listed name forced to belong to $A$ be identified with some $f(x)$. These requests are dense, and finite tuples and formula codes fit in $L$. To satisfy them together, maintain a compatible partial choice of conditions, one per request. Chains have unions. Closure supplies a common extension from which any missing request can be met. The fixed point construction in `Decision.lean` thus yields a simultaneous solution.

Add the witnesses and repeat for countably many stages. Closure gives a common stronger condition $q$. Let $C$ be the union of the lists. Every finite tuple of $C$ occurs at some stage. The quotient of $C$ by equality forced at $q$, with membership read at $q$, satisfies the ordinary truth lemma by induction on formulas. Decisions handle negation, and the chosen witnesses handle existential quantification. Consequently this quotient $M$ satisfies pure ZF. Its members of $A$ are exactly the classes of the $f(x)$.

See `Selection.lean`, `Decisive.lean` and `DecisiveZF.lean`.

## 5. Why no unsupported traces appear

Let $z\in C$ and take an equivariant family of tests $t(y)\in C$. Each assertion $t(y)\in z$ has been decided at $q$. Take a support for $z$ and enlarge its vertex part by a vertex support for every $x$ occurring in a row label of that support. This gives a finite set $E$. Every $g$ fixing $E$ fixes each of those fibres.

We can lift $g$ to fix the entire support of $z$ while making the image of $q$ compatible with $q$. Use the identity row permutation on every fixed fibre. For moved fibres list all row indices used anywhere by $q$ as $(u_i)_{i\in L}$, padding if necessary. Identify each $u_i\in K$ with a bit function on $L$. At the coordinate encoding $(i,j)$, flip the bit precisely when $u_i$ and $u_j$ agree there. This single mask defines an involution sending every used row index away from every used row index. Indeed, the image of $u_i$ differs from $u_j$ at that coordinate. Hence the two assignments agree wherever they overlap.

By symmetry the lifted condition decides $t(gy)\in z$ as $q$ decides $t(y)\in z$. Compatibility forces agreement with the decision already made at $q$ for $t(gy)\in z$. Thus $E$ supports the trace on $y$. See `BitSystem.lean` and `Trace.lean`.

Apply this first to $t(x)=f(x)$. By `PowerRealization.lean`, every internal subset of $A$ has a supported trace $D$, hence equals the class of $k(D)$ by Extensionality. Next use the unordered pair tests for each family of points. Every internal relation has a supported trace, and the initial relation codes realize every supported trace. `FrameRealization.lean` packages these two directions of incidence transport. `Realization.lean` applies them to $A$ and $\mathcal P^M(A)$ in the same model, providing the transfer required by `Reduction.lean`.
