# The minimum polynomial differential order of one squared distance in the planar three-body problem

**Amos Poznanski** · Lean 4 and Mathlib · Apache-2.0

Imagine measuring the squared separation of one fixed pair of bodies at a single instant, together with successive time derivatives. For three bodies in the plane, the first seven numbers can vary independently on a local patch in every open family of collision-free states. Adding the eighth number forces a polynomial relation on some such patch. Thus the least possible order of a shared polynomial differential law is **seven**.

## Precisely what is proved

Fix integers $N\geq 2$, $d\geq 1$, positive real masses $m_1,\ldots,m_N$ and distinct labels $i,j$. A state consists of all positions and velocities in $\mathbb R^d$, with no coincident positions. Use physical time and the vector field $X$ given by

$$
\dot q_i=v_i,\qquad
\dot v_i=\sum_{a\ne i}m_a\frac{q_a-q_i}{\lVert q_a-q_i\rVert^3}.
$$

The gravitational constant is one. The inverse-square force magnitude is used in every dimension. Write $y_0=\lVert q_j-q_i\rVert^2$ and $y_{k+1}=D y_k[X]$. All formal claims concern these Lie derivatives as functions of the state. The code defines total functions and restricts the relevant states to the collision-free domain.

An order bound $k$ means there is a **single nonzero real polynomial** $P$ in $k+1$ variables and a **nonempty open set** of collision-free states, open in the full position and velocity space, on which $P(y_0,\ldots,y_k)=0$. Coefficients may depend on the fixed masses and labels. Energy, angular momentum, initial state and time are not additional arguments. The polynomial may omit some of its variables.

### Upper bound

`NBody.existence` proves that such a law exists with

$$
M=2(N-1),\qquad s=\min(d,M),\qquad k=Ms-s(s-1)/2.
$$

This applies to all the body counts, dimensions, masses and pairs specified above. The open set is existential. The theorem supplies no coefficient list or degree bound.

### Planar rank

`NBody.planar_full` proves that when $N=3$ and $d=2$, every nonempty open set of collision-free states contains a point where the map $(y_0,\ldots,y_6)$ has a surjective strict Fréchet derivative. This holds for every fixed positive mass triple, including equal masses, and every distinct pair of labels. Rank can drop at individual states.

### Minimum order

`NBody.planar_minimum` proves that in the same planar case the least $k$ in the definition above is 7. A common polynomial exists through $y_7$. No nonzero polynomial in $y_0,\ldots,y_6$ vanishes on any nonempty open family. This leaves room for shorter laws along individual special orbits. It does not assert global state recovery, solve the trajectory in closed form or prove sharpness in other dimensions.

## How the proof works

1. **Count scalar inputs.** Express the dynamics through scalar products of relative positions and velocities. At each state, successive reflections align a vector with a coordinate axis. Recurse on the remaining tails. At most $Ms-s(s-1)/2$ real coordinates generate the scalar products. The argument includes rank-deficient configurations. The Lie derivative rules preserve algebraicity over those coordinates and the masses, since all the inverse separations are algebraic there.
2. **Get one common law.** The field generated over the rationals by finitely many masses is countable. At every state, algebraic dependence supplies some nonzero polynomial over that field. Their zero sets are relatively closed by continuity. The Baire category theorem gives one with nonempty interior in the open collision-free domain.
3. **Construct a planar rank witness.** Scale velocities by $V$ and use the parameter $e=V^{-2}$. Normalize the output rows to retain the first gravitational correction in orders 3 through 6. The proof derives the scaling identity directly from the Newtonian vector field and proves joint regularity including $e=0$. In relative coordinates from the first observed body, choose positions $(3,0),(0,4)$ and unscaled velocities $(1,2),(1,-1)$ for the second observed body and the remaining body. At zero parameter the first three rows have a triangular minor with determinant 288 and vanish on the four remaining-body directions. The last four rows on those directions equal the exact rational matrix `B2` after dividing row $j$ by the remaining mass times $j!$ for $j=0,1,2,3$. Lean differentiates the coefficient expressions, proves this matrix identity, and checks an explicit right inverse. Continuity gives a positive parameter and hence a physical full-rank state.
4. **Reach every open family.** The jet map is real analytic away from collisions. Perturb a point of the requested open set by a small multiple of the witness configuration rotated by a quarter turn in the position plane. Only finitely many multipliers can make a relative position parallel to its witness counterpart. Avoiding those values gives an entire line through the witness free of collisions. Analytic uniqueness along that line propagates nonvanishing of a minor to some point in the requested open set.
5. **Exclude shorter laws.** A surjective strict derivative gives a local open image, also after projection to an initial segment of the seven measurements. A real polynomial that vanishes on an open subset is identically zero.

## Reproduction

The statements and definitions are in [Challenge.lean](Challenge.lean). Its three proof placeholders are deliberate. [Solution.lean](Solution.lean) contains the complete proof without placeholders. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The two modules are checked separately against [comparator.json](comparator.json). No external computation or data file is needed for a proof step.

With the pinned toolchain, Mathlib dependencies and a Linux environment supporting bubblewrap, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The GitHub workflow invokes the pinned Palomar mechanical preflight for the pushed commit. That is a separate check from the local command.

## Provenance and limits of review

The project developed from private three-body and N-body experiments directed by Amos Poznanski. Earlier drafts conjectured an exact order for additional dimensions and body counts. This repository reports the proved scope above and is the first public presentation by this project of these formal results. It incorporates the project's earlier private Lean development. We make no claim of historical priority.

For background, [Dullin on reduced N-body dynamics](https://arxiv.org/abs/1207.5883) discusses the role of scalar products. Wang and Sontag, *Orders of Input/Output Differential Equations and State-Space Dimensions* (1995), provide context for differential order and state dimension. The proof here derives the rank for this fixed observable directly. Neither paper is a formal dependency or claimed to contain the planar theorem.

Amos Poznanski directed the investigation, selected the question and authorized this release as author and maintainer. OpenAI assistants performed substantial mathematical reasoning, symbolic searches, proof construction, Lean implementation, checks and writing. The earlier qualitative-first search proposed expressions for testing. The Lean proof checks its own identities. The project has received automated and AI-assisted checks. External human peer review and a conclusive novelty assessment remain outstanding.

Licensed under [Apache-2.0](LICENSE).
