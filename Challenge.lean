module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace NBody
open Filter Set
open scoped Topology
variable {N d : ℕ}
abbrev Space (N d : ℕ) := Fin N → Fin d → ℝ
abbrev State (N d : ℕ) := Space N d × Space N d

/-- Squared Euclidean distance for one labeled pair. -/
def dist2 (q : Space N d) (i j : Fin N) : ℝ := ∑ a, (q j a - q i a)^2
def Free (x : State N d) : Prop := ∀ i j, i ≠ j → 0 < dist2 x.1 i j
/-- Newtonian physical-time vector field with gravitational constant one. -/
def field (m : Fin N → ℝ) (x : State N d) : State N d :=
  (x.2, fun i a => ∑ j : Fin N, if i = j then 0 else
    m j * (x.1 j a - x.1 i a) / (Real.sqrt (dist2 x.1 i j))^3)

/-- Lie derivatives of the labeled squared separation, indexed from zero. -/
def obs (m : Fin N → ℝ) (i j : Fin N) : ℕ → State N d → ℝ
  | 0 => fun x => dist2 x.1 i j
  | k+1 => fun x => fderiv ℝ (obs m i j k) x (field m x)

def order (N d : ℕ) : ℕ :=
  let M := 2 * (N-1)
  let s := min d M
  M*s - s*(s-1)/2

def jets (m : Fin N → ℝ) (i j : Fin N) (r : ℕ) (x : State N d) : Fin r → ℝ :=
  fun k => obs m i j k.val x

/-- One nonzero real polynomial on a common nonempty open collision-free family. -/
def Law (d : ℕ) (m : Fin N → ℝ) (i j : Fin N) (k : ℕ) : Prop :=
  ∃ (p : MvPolynomial (Fin (k+1)) ℝ) (U : Set (State N d)),
    p ≠ 0 ∧ IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, Free x) ∧
    ∀ x ∈ U, MvPolynomial.eval (jets m i j (k+1) x) p = 0

/-- Every such open set contains a state where the jet derivative is onto. -/
def Full (d : ℕ) (m : Fin N → ℝ) (i j : Fin N) (r : ℕ) : Prop :=
  ∀ U : Set (State N d), IsOpen U → U.Nonempty → (∀ x ∈ U, Free x) →
    ∃ x ∈ U, ∃ A : State N d →L[ℝ] (Fin r → ℝ),
      HasStrictFDerivAt (jets m i j r) A x ∧ Function.Surjective A

def ExistenceClaim : Prop :=
  ∀ (n e : ℕ), 2 ≤ n → 1 ≤ e → ∀ m : Fin n → ℝ, (∀ a, 0 < m a) →
    ∀ i j : Fin n, i ≠ j → Law e m i j (order n e)

/-- The universal upper bound with fixed positive masses. -/
theorem existence : ExistenceClaim := by
  sorry

/-- Rank seven is attained in every open family for the planar three-body problem. -/
theorem planar_full (m : Fin 3 → ℝ) (hm : ∀ a, 0 < m a)
    (i j : Fin 3) (hij : i ≠ j) : Full 2 m i j 7 := by
  sorry

/-- With the masses fixed, the least order of a shared polynomial law is seven. -/
theorem planar_minimum (m : Fin 3 → ℝ) (hm : ∀ a, 0 < m a)
    (i j : Fin 3) (hij : i ≠ j) : IsLeast {k | Law 2 m i j k} 7 := by
  sorry

end NBody
end
