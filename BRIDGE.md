# From finite comparisons to the external relation

Let $M$ be a model of pure ZF and let $T$ be one of its sets. Write $|T|_M$ for the external collection of elements of $T$ as computed by $M$. For each $R$ of $M$, write
$$
E_R(x,y)\quad\Longleftrightarrow\quad M\models\{x,y\}\in R.
$$
The frame on $T$ uses $|T|_M$ for its points. An arbitrary object of $M$ serves as a graph code. The tests only inspect $E_R$ on those points. Loops are allowed. Two different codes can present exactly the same graph.

## The sufficient comparison

Put $P=\mathcal P^M(S)$. We seek an external bijection $f:|S|_M\to |P|_M$ with the following two properties.

1. For each $R$ there is $Q$ satisfying $E_R(x,y)\leftrightarrow E_Q(f(x),f(y))$ for all $x,y\in |S|_M$.
2. For each $Q$ there is $R$ satisfying the same equivalence.

There is no demand that $f$ send a graph code to a corresponding graph code. For example, if $R\in |S|_M$, its use as a point can be matched independently of its use as a graph. This distinction makes the comparison weaker than a requirement to preserve all of membership. The two conditions are sufficient for the seven axioms. The project does not claim they are necessary.

## Obtaining the comparison

For every natural number $n$, the graph construction and pure realization give a model $M_n$ of ZF, a set $S_n$, and its internal power set $P_n$, with equal finite incidence types of depth $4n$. The choice of $M_n$ and $S_n$ may vary with $n$. See [GRAPH.md](GRAPH.md), [SYMMETRIC.md](SYMMETRIC.md) and `ZFF.finite_of_copy`.

In one round we take an arbitrary ambient object and request an answer for each of its four roles. On each side it is a potential point and a graph code. A point request outside the domain can pass. A valid position records a partial matching of points preserving equality in both directions, and matches graph codes so that every selected incidence agrees on every matched pair. Each round adds to the position and preserves the previous answers. Equality of the initial types supplies replies for $n$ rounds by the four successive extension tests in `EF.winsFrom`.

Take the ultraproduct over a nonprincipal ultrafilter on the naturals containing all tails. The proof constructs the ultrafilter and proves transfer of pure ZF, including both schemes and the formula for being a subset. After $k$ rounds, coordinate $i$ has a valid position with $\max(i-k,0)$ rounds left. The next request can be answered at every coordinate with $i\ge k+1$. That tail belongs to the ultrafilter, so these answers suffice in the product. This yields a strategy that can always extend its current position. See `Filter.lean`, `Ultraproduct.lean` and `Limit.lean`.

To use the strategy, start with the two product elements $S,P$. Repeatedly add the four replies for every object on the current finite list. Also add pure Skolem witnesses for the first finitely many formula codes on tuples from the list, increasing the code and tuple bounds at every step. In the union every object has replies, and every finite tuple has all its required witnesses. The Tarski–Vaught argument in `Hull.lean` gives pure ZF in this substructure, together with the correct internal subset and pair-incidence tests.

The union of the positions remains valid. Any given incidence uses only finitely many matches, which occur together by some stage. Restrict to the hull. The point answers now give a bijection, since equality is preserved and reflected and both sides are covered. The graph answers give exactly the two conditions above. These arguments are in `Game.lean` and `Bridge.lean`. From here on $M$ denotes this hull.

## Recovering the seven axioms

Inside the metatheory put
$$
F(x,y)\quad\Longleftrightarrow\quad x\in |S|_M\ \land\ f(x)=y.
$$
Lean totalizes $f$ away from the point domain for convenience. The domain test makes those extra values immaterial. Domain, codomain, injectivity including functionality, and surjectivity follow immediately.

**Images and preimages.** A subset $A$ is recoverable by testing loops in the graph coded by $\mathcal P^M(A)$, since $\{x\}\subseteq A$ exactly when $x\in A$. Transport these loops forward and use pure Separation on $P$. The resulting set represents $f[A]$ for every internal $A\subseteq S$. Transport backward and separate on $S$ to get the preimage of every internal set. Each use of Separation has a graph code as an ordinary set parameter.

**U.** Apply ordinary Union to the represented image $f[A]$.

**UC.** Form the represented images of the two inputs. Separate from $P$ the unordered pairs $\{x,z\}$ for which some $y$ gives $\{x,y\}$ in the first image and $\{y,z\}$ in the second. Take the represented preimage of that set. No endpoints have to be distinct.

**UIRS.** On $P$, form the graph relating $u,v$ when $u\cap v$ has a member. Transport it backward to a code $R$ on $S$. First remove every nonpair from $R$ by pure Separation, because incidence ignores extra objects in a code. Take the represented preimage of the filtered code. A value $f(x)$ belongs to the filtered code exactly when it is a pair $\{a,b\}$ with $f(a)$ and $f(b)$ overlapping.

All four constructions are in `Incidence.lean`. Nothing here selects the varying pairs $\langle x,f(x)\rangle$ into one internal set. In fact `Models.no_graph` proves that no set can code this relation even on the relevant rectangle. The only use of $F$ in the syntax of the target axioms occurs in the seven extra axioms. The proof of consistency then applies soundness of the calculus to the constructed model.
