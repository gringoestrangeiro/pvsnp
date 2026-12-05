# Unified Algebraic Contraction and Derivation (UACD)

## Technical breakdown: how the mechanism works

A mathematical walkthrough of the inputs, outputs, computational mechanism and formal proofs in the Lean implementation, distinguishing the active closure machinery from separate research explorations. The Python prototype implements the same underlying algebraic approach.

## 1. The mechanism in one paragraph

Assign each vertex of a graph a colour in $\mathbb F_3=\{0,1,2\}$. Translate each edge into a polynomial equation enforcing different colours at its endpoints. A graph is not 3-colourable precisely when these equations have no common solution. Algebraic refutation establishes this by deriving the constant $1$ from equations that must all equal zero. UACD searches for such a contradiction through bounded-degree polynomial multiplication, normalisation and Gaussian elimination, while the formal derivation framework certifies the validity of its algebraic consequences. The Hajós framework separately establishes refutation completeness by keeping a degree constant.

## 2. Algebraic representation of graph colouring

All arithmetic takes place over the finite field

$$\mathbb F_3=\mathbb Z/3\mathbb Z=\{0,1,2\}.$$

Every nonzero field element squares to one:

$$a\ne 0\quad\Longrightarrow\quad a^2=1\qquad(a\in\mathbb F_3).$$

Assign each vertex $v$ a colour $y_v\in\mathbb F_3$. For an edge $(u,v)$, define

$$\boxed{E(u,v)=(y_u-y_v)^2-1.}$$

Equivalently, in characteristic three,

$$E(u,v)=y_u^2+y_uy_v+y_v^2-1.$$

The edge constraint satisfies

$$E(u,v)=\begin{cases}-1,&y_u=y_v,\\0,&y_u\ne y_v.\end{cases}$$

Therefore, for a graph $G=(V,\mathcal E)$,

$$G\text{ is 3-colourable}\iff\exists y\in\mathbb F_3^{|V|}:\ \forall (u,v)\in\mathcal E,\ E(u,v)=0.$$

This is represented by `PCTight.E` and `PCTight.Lin` in Lean, and `edge(u,v)` in Python.

## 3. Algebraic contraction and contradiction

Let the input equations be $p_1(y)=0,\ldots,p_m(y)=0$. An algebraic refutation can be expressed as

$$\boxed{\sum_{j=1}^{m}c_j(y)p_j(y)=1}$$

where equality is interpreted as equality of polynomial functions over $\mathbb F_3$ (or equivalently modulo the field relations $y_i^3-y_i=0$). Evaluating at a hypothetical common solution yields

$$0=1,$$

which is impossible.

The closure mechanism constructs consequences using four operations:

1. Initialise the basis with the input equations.
2. Multiply a known-zero polynomial by a variable, provided the degree budget permits it:

   $$p\longmapsto y_vp,\qquad \deg(p)<d.$$

3. Normalise using the finite-field identity and combine rows through Gaussian elimination:

   $$\boxed{y_v^3=y_v},\qquad (p,q)\longmapsto ap+bq,\quad a,b\in\mathbb F_3.$$

4. Stop with a refutation when the constant $1$ is derived. Otherwise, exhausting the bounded closure establishes no refutation within that closure, not satisfiability by itself.

### Fixed-degree basis

The monomial coordinate space is

$$\mathcal M_d(n)=\left\{\prod_{i=1}^{n}y_i^{\alpha_i}:\ \alpha_i\in\{0,1,2\},\ \sum_{i=1}^{n}\alpha_i\le d\right\}.$$

For fixed $d$, its dimension is $O(n^d)$. The number of possible polynomials is much larger; the engine represents their span through an independent linear basis rather than enumerating them.

At degree four, the Lean monomial-list bound and computational fuel-budget bound are

$$M(n)\le 5(n+1)^4,$$

$$\begin{aligned}C(n)&\le [5(n+1)^4+1]\,[5(n+1)^4] \, n\,[5(n+1)^4]\\&=125n(n+1)^{12}+25n(n+1)^8\\&=O(n^{13}).\end{aligned}$$

These are basis-size and fuel-budget bounds. The bound uses the Lean definition `natPow n 4 = (n+1)^4`.

The graph $K_4$ is refuted at degree three and supplies the base case for the structural argument in Section 6.

### Recursive algebraic contraction: quartic cancellation

The recursive formulation used in the fold-bridge experiments isolates the recovery of quadratic consequences from quartic relations. Let $S$ denote the retained edges, and let $\mathcal P_{\le j}$ be the space of reduced polynomial functions of total degree at most $j$ over $\mathbb F_3$. All products below are normalised using $y_v^3=y_v$.

**Initial quadratic space:**

$$V_2^{(0)}=\operatorname{span}_{\mathbb F_3}\{E_g:g\in S\}.$$

**Generate cubic relations:**

$$O_3^{(k)}=\operatorname{span}_{\mathbb F_3}\{y_vQ:Q\in V_2^{(k)},\ v\in V\}.$$

**Generate quartic relations:**

$$V_4^{(k)}=V_2^{(k)}+\operatorname{span}_{\mathbb F_3}\{y_vR:R\in O_3^{(k)},\ v\in V\}.$$

**Contract back to quadratic consequences:**

$$\boxed{V_2^{(k+1)}=V_4^{(k)}\cap\mathcal P_{\le 2}.}$$

Gaussian elimination cancels higher-degree coefficients to recover lower-degree consequences. These consequences are fed back into the next iteration, allowing further derivations without increasing the maximum degree chosen.

The quadratic spaces form an ascending chain:

$$V_2^{(0)}\subseteq V_2^{(1)}\subseteq\cdots\subseteq\mathcal P_{\le 2}.$$

Since the ambient quadratic space has finite dimension, the chain stabilises after at most $\dim\mathcal P_{\le 2}$ strict increases. Denote its stabilised space by $V_2^{(*)}$.

#### Fold-bridge product obligations

For the fold configuration, write $A=\operatorname{Lin}(x,y_1)$, $B=\operatorname{Lin}(x,y_2)$ and $L=\operatorname{Lin}(u,v)$ for a retained edge $(u,v)$. Here the variables in each linear expression denote the corresponding vertex colours. The target is

$$\boxed{AL,\ BL\in V_2^{(*)}}$$

which, when achieved, supplies the degree-four derivations

$$S\vdash_4 AL,\qquad S\vdash_4 BL,$$

where $S$ in the derivation judgment denotes the equations of the retained edges.

The reported fold-bridge experiment tested two folds on an 11-vertex, 20-edge Mycielski graph. Both children were reported tight at degree four but not degree three. The reported results were 40/40 successful $AL$ derivations and 40/40 successful $BL$ derivations, with maximum degree four and no additional hypotheses in the tested construction. These are finite experimental results, not a proof of the product obligations for every eligible fold.

#### Correspondence to UACD

| Recursive mathematical operation | UACD Python implementation | Formal derivation counterpart |
|---|---|---|
| Initialise $V_2^{(0)}$ | `edge()` and `insert()` | `ax` |
| Generate $O_3^{(k)}$ and $V_4^{(k)}$ | `times_var()` | `mulv` |
| Normalise field powers | `normal()` and precomputed multiplication indices | `congr` |
| Cancel higher-degree coefficients | `reduce()` | `lin` |
| Retain independent consequences | `insert()` | Proof-carrying basis construction in `DPoly` |
| Feed new low-degree rows back into closure | Closure queue | Repeated degree-bounded derivation |

The recurrence is a specialised, quadratic-recovery formulation of the underlying UACD operations. The general solver maintains a broader degree-four basis and also processes eligible odd-degree rows.

## 4. Formal polynomial derivation

The Lean judgment `Derives d S p` in `PCTight.lean` states that polynomial $p$ is derivable from axioms $S$ within degree budget $d$. Write this judgment as

$$S\vdash_d p.$$

Its four inference rules are:

| Rule | Mathematical meaning |
|---|---|
| `ax` | An input axiom of degree at most $d$ is derivable. |
| `lin` | Linear combinations of derived polynomials are derivable. |
| `mulv` | Multiplication by one variable is permitted below the degree cap. |
| `congr` | Pointwise-equivalent polynomials within the degree budget can be substituted. |

$$\frac{p\in S,\ \deg(p)\le d}{S\vdash_d p}\qquad\frac{S\vdash_d p,\ S\vdash_d q}{S\vdash_d ap+bq}\quad(a,b\in\mathbb F_3)$$

$$\frac{S\vdash_d p,\ \deg(p)<d}{S\vdash_d y_vp}\qquad\frac{S\vdash_d p,\ \deg(q)\le d,\ p\equiv q}{S\vdash_d q}$$

Here $p\equiv q$ means equality at every field assignment. This is a mathematical premise of the rule, not a requirement that the closure engine enumerate assignments.

`DPoly` in `Closure4Port.lean` bundles each polynomial with its formal `Derives` proof. Soundness is therefore enforced through the type system:

$$\boxed{\left(S\vdash_d p\right)\ \land\ \left(\forall s\in S,\ s(y)=0\right)\ \Longrightarrow\ p(y)=0.}$$

The contraction mechanism computes the consequences; the derivation framework proves their validity.

## 5. Two engines, one mathematical approach

The repository contains two independently implemented Lean engines. Neither calls the other.

| Implementation | Role and established properties |
|---|---|
| `Closure4Port.lean` | `buildClosure` and `checkMembership`: proof-carrying polynomial closure, soundness, totality, basis-size and fuel-budget bounds. This implementation has not been linked to a universal completeness theorem. |
| `PCCert.lean` / `PCCertSize.lean` | `certify`, `certifyT`, `check` and `run`: bitset-based closure, explicit certificate generation and replay. This implementation is linked to the Hajós completeness theorem at some degree. |

The second engine records explicit `edge`, `mul` and `comb` steps and verifies the resulting certificate independently. Both implement the same broad algebraic method, with separate formal soundness arguments.

## 6. Structural completeness: the Hajós framework

`PCHajosThm.hajos_rec` formalises a recursive construction of non-3-colourable graphs from $K_4$. The fold argument establishes the degree transition

$$\operatorname{TightU}(d,G_1)\land\operatorname{TightU}(d,G_2)\ \Longrightarrow\ \operatorname{TightU}(d+1,G).$$

Starting at degree three, a construction of fold depth $k$ gives a refutation degree upper bound

$$d\le 3+k.$$

This is a sufficient bound.

For valid loop-free graphs, `PCHajosThm.refuted_some_degree` establishes

$$\neg\operatorname{Colorable}(G)\ \Longrightarrow\ \exists k\in\mathbb N:\ \operatorname{answerT}(G,3+k)=\mathrm{true}.$$

`PCHajosBudget` refines this argument: joins and certain merges preserve the degree, while an entire consecutive costly merge episode can be absorbed within a single additional degree. `builtM1_refuted` establishes degree-four refutation for the class `BuiltM 1`:

$$\boxed{\operatorname{BuiltM}(1,G)\ \Longrightarrow\ S_G\vdash_4 1.}$$

The supplied technical summary identifies universal completeness at one fixed degree as an open step, including the separate `FoldStep`, `Collapse` and `KeyStep` attempts.

## 7. The integrator: a separate counting approach

`Integrator.lean` explores exact counting of graph colourings through two equivalent representations. For each vertex, let $\theta_v=2\pi y_v/3$. The vertex-side expression is

$$N(G)=\sum_{y\in\mathbb F_3^n}\prod_{(u,v)\in\mathcal E}\frac{2-2\cos(\theta_u-\theta_v)}{3}.$$

Each edge factor is one when the colours differ and zero otherwise. Thus the product is an indicator of a valid colouring.

Using cube roots of unity gives a second representation, summing over mod-three conserved edge flows:

$$3^mN(G)=3^n(-1)^m\sum_{f\in\mathcal F(G)}(-2)^{z(f)},$$

where $m=|\mathcal E|$, $\mathcal F(G)$ is the space of conserved flows, and $z(f)$ counts zero-labelled edges. With $B$ the oriented incidence matrix, the flow constraint is

$$Bf=0\pmod 3.$$

The file explores reductions through `WEdge`, `series`, `parallel`, `contract`, `coreSum` and `contractionHolds`, contracting low-degree vertices and merging parallel edges.

The supplied dependency audit reports that other modules use the integrator's graph and monomial definitions, not its counting machinery. 

## 8. Glossary

| Term | Meaning | Source |
|---|---|---|
| Algebraic contraction | Bounded-degree polynomial closure, normalisation and elimination | `Closure4Port.lean` |
| Formal derivation | Proof judgment `Derives`, certifying algebraic consequences | `PCTight.lean` |
| Certifying closure | Explicit refutation certificates and their verification | `PCCert.lean`, `PCCertSize.lean` |
| Integrator | Graph and monomial primitives; separate exact-counting machinery | `Integrator.lean` |
| Fixed degree | A bound on monomial degree, four in the main closure implementation | `Closure4Port.lean`, `PCCert.lean` |
| Structural completeness | Hajós refutation at constant-degree, with a degree-four theorem for a specified construction class | `PCHajosThm.lean`, `PCHajosBudget.lean` |
