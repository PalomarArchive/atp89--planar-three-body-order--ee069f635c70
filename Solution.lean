module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! ## Target -/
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

/-- Vanishing on a neighborhood suffices. Restrict to lines through its center. -/
theorem local_zero {r : ℕ} (p : MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ)
    (h : ∀ᶠ z in 𝓝 x, MvPolynomial.eval z p = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro y
  let L : ℝ → Fin r → ℝ := fun t i => x i + t * (y i - x i)
  let H := MvPolynomial.eval₂Hom (Polynomial.C : ℝ →+* Polynomial ℝ)
    (fun i : Fin r => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))
  have ev (t : ℝ) : Polynomial.eval t (H p) = MvPolynomial.eval (L t) p := by
    have e : (Polynomial.evalRingHom t).comp H = MvPolynomial.eval (L t) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [H]
      · intro i
        simp [H, L]
    exact DFunLike.congr_fun e p
  have hc : Continuous L := continuous_pi fun i =>
    continuous_const.add (continuous_id.mul continuous_const)
  have he : Tendsto L (𝓝 0) (𝓝 x) := by
    have hz : L 0 = x := by ext; simp [L]
    simpa only [hz] using (hc.tendsto 0)
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), MvPolynomial.eval (L t) p = 0 := he.eventually h
  obtain ⟨U,hu,ho,h0⟩ := mem_nhds_iff.mp hh
  obtain ⟨a,b,hab,hs⟩ := ho.exists_Ioo_subset ⟨0,h0⟩
  have hp : H p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite hab).mono
    intro t ht
    change Polynomial.eval t (H p) = Polynomial.eval t 0
    rw [ev, Polynomial.eval_zero]
    exact hu (hs ht)
  have h1 := ev 1
  have hl : L 1 = y := by ext; simp [L]
  simpa [hl, hp] using h1.symm

theorem no_shorter {m : Fin N → ℝ} {i j : Fin N} {r k : ℕ}
    (hr : Full d m i j r) (hk : k < r) : ¬ Law d m i j k := by
  rintro ⟨p,U,hp,ho,hn,hf,hpU⟩
  obtain ⟨x,hx,A,ha,hs⟩ := hr U ho hn hf
  let B : (Fin r → ℝ) →L[ℝ] (Fin (k+1) → ℝ) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.castLE hk a)
  have hB : Function.Surjective B := by
    intro y
    refine ⟨fun i => if h : i.val < k+1 then y ⟨i.val,h⟩ else 0, ?_⟩
    ext a
    change (if h : a.val < k+1 then y ⟨a.val,h⟩ else 0) = _
    simp [a.isLt]
  have hg : HasStrictFDerivAt (jets m i j (k+1)) (B.comp A) x :=
    B.hasStrictFDerivAt.comp x ha
  have ht : Function.Surjective (B.comp A) := hB.comp hs
  have hm := hg.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr ht)
  apply hp
  apply local_zero p (jets m i j (k+1) x)
  rw [← hm]
  exact Filter.eventually_map.mpr (Filter.eventually_of_mem (ho.mem_nhds hx) hpU)

end NBody
end

/-! ## Gram -/
noncomputable section
namespace NBody
variable {d n : ℕ}

def ip (u v : Fin d → ℝ) : ℝ := ∑ a, u a * v a

theorem flip_ip (u v : Fin d → ℝ) : ip u v = ip v u := by
  simp [ip, mul_comm]

theorem ip_sub (u v w : Fin d → ℝ) : ip (u-v) w = ip u w - ip v w := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

theorem reflect_axis (v : Fin (d+1) → ℝ) :
    ∃ F : (Fin (d+1) → ℝ) → (Fin (d+1) → ℝ),
      (∀ x y, ip (F x) (F y) = ip x y) ∧ (∀ a : Fin d, F v a.succ = 0) := by
  let t := Real.sqrt (ip v v)
  let e : Fin (d+1) → ℝ := Fin.cons t 0
  have ht : ip e e = ip v v := by
    have h : 0 ≤ ip v v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    unfold ip
    rw [Fin.sum_univ_succ]
    simpa [e, t, ip, pow_two] using (Real.sq_sqrt h)
  let u := v-e
  by_cases hu : ip u u = 0
  · have he : v = e := by
      have ha := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _)).mp hu
      ext i
      exact sub_eq_zero.mp (show u i = 0 from mul_self_eq_zero.mp (ha i (Finset.mem_univ _)))
    exact ⟨id, fun _ _ => rfl, fun a => by simp [he,e]⟩
  let c := fun x => 2 * ip u x / ip u u
  let F := fun x a => x a - c x * u a
  refine ⟨F, ?_, ?_⟩
  · intro x y
    have hex : ip (F x) (F y) = ip x y - c x * ip u y - c y * ip u x +
        (c x * c y) * ip u u := by
      simp only [ip, F, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [hex]
    unfold c
    field_simp
    ring
  · have hc : c v = 1 := by
      apply (div_eq_one_iff_eq hu).mpr
      unfold u
      rw [ip_sub, ip_sub v e (v-e), flip_ip v (v-e), flip_ip e (v-e),
        ip_sub, ip_sub, ht, flip_ip e v]
      ring
    intro a
    simp [F, hc, u, e]

def budget (n d : ℕ) := n * min d n - min d n * (min d n - 1) / 2

theorem budget_step (n d : ℕ) : budget (n+1) (d+1) = n+1 + budget n d := by
  unfold budget
  rw [min_add_add_right]
  generalize hs : min d n = s
  have h : s ≤ n := hs ▸ min_le_right d n
  have ht : s * (s-1) ≤ n*s := Nat.mul_le_mul h (Nat.sub_le _ _)
  have he : (s+1)*s = s*(s-1)+2*s := by
    cases s with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one]; ring
  rw [Nat.add_sub_cancel, he, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem compress (K : Type) [Field K] [Algebra K ℝ] (v : Fin n → Fin d → ℝ) :
    ∃ S : Finset ℝ, S.card ≤ budget n d ∧
      ∀ B : Subalgebra K ℝ, (∀ a ∈ S, a ∈ B) → ∀ i j, ip (v i) (v j) ∈ B := by
  classical
  induction d generalizing n with
  | zero =>
    exact ⟨∅, Nat.zero_le _, fun B _ i j => by simp [ip]⟩
  | succ d ih =>
    cases n with
    | zero => exact ⟨∅, Nat.zero_le _, fun B _ i => Fin.elim0 i⟩
    | succ n =>
      obtain ⟨F,hF,h0⟩ := reflect_axis (v 0)
      let w := fun (i : Fin (n+1)) (a : Fin d) => F (v i) a.succ
      obtain ⟨S,hs,hw⟩ := ih (fun i : Fin n => w i.succ)
      let T := Finset.univ.image (fun i => F (v i) 0)
      refine ⟨T ∪ S, ?_, ?_⟩
      · rw [budget_step]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add
          (Finset.card_image_le.trans (by simp)) hs)
      intro B hb i j
      have hmem (k) : F (v k) 0 ∈ B :=
        hb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      have hw0 : w 0 = 0 := funext h0
      have tail : ip (w i) (w j) ∈ B := by
        cases i using Fin.cases with
        | zero => simp [hw0, ip]
        | succ i =>
          cases j using Fin.cases with
          | zero => simp [hw0, ip]
          | succ j => exact hw B (fun a ha => hb a (Finset.mem_union_right _ ha)) i j
      rw [← hF, ip, Fin.sum_univ_succ]
      exact B.add_mem (B.mul_mem (hmem i) (hmem j)) tail
end NBody
end

/-! ## Motion -/
noncomputable section
namespace NBody
open Filter Set
open scoped Topology
variable {N d : ℕ}

theorem free_open : IsOpen {x : State N d | Free x} := by
  simp only [Free, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const ?_
  unfold dist2
  fun_prop

theorem free_inhabited (hd : 1 ≤ d) : {x : State N d | Free x}.Nonempty := by
  refine ⟨(fun i _ => (i.val : ℝ), 0), ?_⟩
  intro i j hij
  have hn : (j.val : ℝ) ≠ i.val := by
    exact_mod_cast (show j.val ≠ i.val from fun he => hij (Fin.ext he.symm))
  exact Finset.sum_pos' (fun a _ => sq_nonneg _)
    ⟨⟨0,hd⟩, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩

def rel (b : Bool) (i j : Fin N) (x : State N d) : Fin d → ℝ :=
  let q := if b then x.2 else x.1
  q j - q i

def compRel (b : Bool) (i j : Fin N) (a : Fin d) : State N d →L[ℝ] ℝ :=
  let Q : State N d →L[ℝ] Space N d := if b then .snd _ _ _ else .fst _ _ _
  let P (k : Fin N) : Space N d →L[ℝ] (Fin d → ℝ) := .proj k
  let A : (Fin d → ℝ) →L[ℝ] ℝ := .proj a
  A.comp ((P j - P i).comp Q)

theorem compRel_eq (b : Bool) (i j : Fin N) (a : Fin d) (x : State N d) :
    compRel b i j a x = rel b i j x a := by cases b <;> rfl

def G (b : Bool) (i j : Fin N) (c : Bool) (k l : Fin N) (x : State N d) :=
  ip (rel b i j x) (rel c k l x)

theorem dist_as_G (i j : Fin N) :
    (fun x : State N d => dist2 x.1 i j) = G false i j false i j := by
  ext x
  simp [dist2, G, rel, ip, pow_two]

theorem G_rule (b : Bool) (i j : Fin N) (c : Bool) (k l : Fin N) (x : State N d) :
    DifferentiableAt ℝ (G b i j c k l) x ∧
    ∀ z, fderiv ℝ (G b i j c k l) x z =
    ip (rel c k l z) (rel b i j x) + ip (rel b i j z) (rel c k l x) := by
  let A := compRel (d := d) b i j
  let B := compRel (d := d) c k l
  let F (a : Fin d) (y : State N d) := A a y * B a y
  have he : G b i j c k l = (fun y : State N d => ∑ a, F a y) := by
    ext y
    simp [F, A, B, compRel_eq, G, ip]
  have hd (a : Fin d) (_ : a ∈ Finset.univ) : DifferentiableAt ℝ (F a) x :=
    (A a).differentiableAt.mul (B a).differentiableAt
  rw [he]
  refine ⟨DifferentiableAt.fun_sum hd, ?_⟩
  intro z
  rw [fderiv_fun_sum hd, sum_apply]
  unfold ip
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold F
  rw [fderiv_fun_mul (A a).differentiableAt (B a).differentiableAt,
    (A a).hasFDerivAt.fderiv, (B a).hasFDerivAt.fderiv]
  simp [A,B,compRel_eq,mul_comm]

inductive Gen (m : Fin N → ℝ) : (State N d → ℝ) → Prop
  | zero : Gen m (fun _ => 0)
  | one : Gen m (fun _ => 1)
  | mass (i) : Gen m (fun _ => m i)
  | gram (b i j c k l) : Gen m (G b i j c k l)
  | add {f g} : Gen m f → Gen m g → Gen m (fun x => f x + g x)
  | sub {f g} : Gen m f → Gen m g → Gen m (fun x => f x - g x)
  | mul {f g} : Gen m f → Gen m g → Gen m (fun x => f x * g x)
  | inv {f} : Gen m f → (∀ x, Free x → f x ≠ 0) → Gen m (fun x => (f x)⁻¹)
  | sqrt {f} : Gen m f → (∀ x, Free x → 0 < f x) → Gen m (fun x => Real.sqrt (f x))
  | agree {f g} : Gen m f → (∀ x, Free x → g x = f x) → Gen m g

variable {m : Fin N → ℝ}

theorem Gen.sum {f : Fin N → State N d → ℝ} (h : ∀ i, Gen m (f i)) :
    Gen m (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset (Fin N), Gen m (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem Gen.dist (m : Fin N → ℝ) (i j : Fin N) :
    Gen m (fun x : State N d => dist2 x.1 i j) := by
  rw [dist_as_G]
  exact .gram ..

theorem Gen.acc (m : Fin N → ℝ) (i : Fin N) (c : Bool) (k l : Fin N) :
    Gen m (fun x : State N d => ip ((field m x).2 i) (rel c k l x)) := by
  let f (j : Fin N) (x : State N d) := if i = j then 0 else
    m j * ((Real.sqrt (dist2 x.1 i j))⁻¹)^3 * G false i j c k l x
  have hf : ∀ j, Gen m (f j) := by
    intro j
    by_cases h : i = j
    · simp only [f, ite_eq_left h]; exact .zero
    simp only [f, ite_eq_right h, pow_succ, pow_zero, one_mul]
    have hpos : ∀ x : State N d, Free x → 0 < dist2 x.1 i j := fun x hx => hx i j h
    have hg := ((Gen.dist m i j).sqrt hpos).inv
      (fun x hx => (Real.sqrt_pos.mpr (hpos x hx)).ne')
    exact ((Gen.mass j).mul ((hg.mul hg).mul hg)).mul (.gram ..)
  apply (Gen.sum hf).agree
  intro x _
  simp only [ip,field,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [f,h]
  simp only [f, ite_eq_right h, G, ip, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [rel, Bool.false_eq_true, ite_false, Pi.sub_apply, div_eq_mul_inv, inv_pow]
  ring

theorem Gen.rate (m : Fin N → ℝ) (b : Bool) (i j : Fin N) (c : Bool) (k l : Fin N) :
    Gen m (fun x : State N d => ip (rel b i j (field m x)) (rel c k l x)) := by
  cases b with
  | false => exact .gram true i j c k l
  | true =>
    apply ((Gen.acc m j c k l).sub (Gen.acc m i c k l)).agree
    intro x _
    exact ip_sub _ _ _

def lie (m : Fin N → ℝ) (f : State N d → ℝ) :=
  fun x => fderiv ℝ f x (field m x)

private theorem c_rule (m : Fin N → ℝ) (a : ℝ) :
    (∀ x : State N d, Free x → DifferentiableAt ℝ (fun _ => a) x) ∧
    Gen m (lie m (fun _ : State N d => a)) := by
  refine ⟨fun _ _ => differentiableAt_const _, Gen.zero.agree ?_⟩
  intro x _
  unfold lie
  rw [(hasFDerivAt_const a x (𝕜 := ℝ)).fderiv]
  rfl

set_option maxHeartbeats 800000 in
theorem Gen.stable {f : State N d → ℝ} (h : Gen m f) :
    (∀ x, Free x → DifferentiableAt ℝ f x) ∧ Gen m (lie m f) := by
  induction h with
  | zero => exact c_rule m 0
  | one => exact c_rule m 1
  | mass i => exact c_rule m (m i)
  | gram b i j c k l =>
    exact ⟨fun x _ => (G_rule b i j c k l x).1,
      ((Gen.rate m c k l b i j).add (Gen.rate m b i j c k l)).agree
        (fun x _ => (G_rule b i j c k l x).2 _)⟩
  | add _ _ u v =>
    refine ⟨fun x hx => (u.1 x hx).add (v.1 x hx), (u.2.add v.2).agree ?_⟩
    intro x hx
    unfold lie
    rw [fderiv_fun_add (u.1 x hx) (v.1 x hx)]
    rfl
  | sub _ _ u v =>
    refine ⟨fun x hx => (u.1 x hx).sub (v.1 x hx), (u.2.sub v.2).agree ?_⟩
    intro x hx
    unfold lie
    rw [fderiv_fun_sub (u.1 x hx) (v.1 x hx)]
    rfl
  | mul p q u v =>
    refine ⟨fun x hx => (u.1 x hx).mul (v.1 x hx),
      ((p.mul v.2).add (q.mul u.2)).agree ?_⟩
    intro x hx
    unfold lie
    rw [fderiv_fun_mul (u.1 x hx) (v.1 x hx)]
    rfl
  | @inv f p hp u =>
    have rule (x) (hx : Free x) :=
      (hasDerivAt_inv (hp x hx)).comp_hasFDerivAt x (u.1 x hx).hasFDerivAt
    have hi := p.inv hp
    refine ⟨fun x hx => (rule x hx).differentiableAt,
      ((Gen.zero.sub (hi.mul hi)).mul u.2).agree ?_⟩
    intro x hx
    unfold lie
    rw [show fderiv ℝ (fun y => (f y)⁻¹) x = _ from (rule x hx).fderiv]
    simp [pow_two]
  | @sqrt f p hp u =>
    have rule (x) (hx : Free x) := (u.1 x hx).hasFDerivAt.sqrt (hp x hx).ne'
    have g := ((Gen.one.add Gen.one).mul (p.sqrt hp)).inv (fun x hx =>
      mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hp x hx)).ne')
    refine ⟨fun x hx => (rule x hx).differentiableAt, (g.mul u.2).agree ?_⟩
    intro x hx
    unfold lie
    rw [(rule x hx).fderiv]
    simp [one_div, one_add_one_eq_two]
  | @agree f g _ h u =>
    have he (x) (hx : Free x) : g =ᶠ[𝓝 x] f :=
      eventually_of_mem (free_open.mem_nhds hx) h
    refine ⟨fun x hx => (he x hx).differentiableAt_iff.mpr (u.1 x hx), u.2.agree ?_⟩
    intro x hx
    unfold lie
    rw [(he x hx).fderiv_eq]

theorem obs_gen (m : Fin N → ℝ) (i j : Fin N) (k : ℕ) :
    Gen m (obs (d := d) m i j k) := by
  induction k with
  | zero => exact Gen.dist m i j
  | succ k h => exact h.stable.2
end NBody
end

/-! ## Baire -/
noncomputable section
namespace NBody
open Set Cardinal
variable {N d r : ℕ}
theorem ctFs (A C : Type) [Countable A] [Countable C] [Zero C] :
    Countable (A →₀ C) := by
  classical
  let e (f : A →₀ C) := f.support.image fun i => (i,f i)
  have he {f g : A →₀ C} (h : e f = e g) (i : A) (hi : f i ≠ 0) : f i = g i := by
    have hh : (i,f i) ∈ e g :=
      h ▸ Finset.mem_image_of_mem (fun j => (j,f j)) (Finsupp.mem_support_iff.mpr hi)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
    cases Prod.mk.inj hj with
    | intro h1 h2 => subst j; exact h2.symm
  apply Function.Injective.countable (f := e)
  intro f g h
  ext i
  by_cases a : f i = 0
  · by_cases b : g i = 0
    · exact a.trans b.symm
    exact (he h.symm i b).symm
  exact he h i a

theorem dependence (K : Type) [Field K] [Algebra K ℝ] (S : Finset ℝ)
    (hs : S.card ≤ r) (y : Fin (r+1) → ℝ)
    (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (S : Set ℝ)) (y i)) :
    ∃ p : MvPolynomial (Fin (r+1)) K, p ≠ 0 ∧ MvPolynomial.aeval y p = 0 := by
  by_contra! h
  have hi : AlgebraicIndependent K y :=
    algebraicIndependent_iff.mpr (fun p hp => by by_contra hn; exact h p hn hp)
  let A := AlgebraicIndependent.matroid K ℝ
  have hin : A.Indep (range y) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hi.to_subtype_range
  have hsub : range y ⊆ A.closure ↑S := by
    unfold A
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (hy i)
  have hc := hin.cardinalMk_le_cRk_of_subset hsub
  rw [Matroid.cRk_closure, Cardinal.mk_range_eq y hi.injective] at hc
  have ht := hc.trans (A.cRk_le_cardinalMk ↑S)
  simp [Cardinal.mk_fintype] at ht
  omega

theorem shared_law (K : Type) [Field K] [Algebra K ℝ] [Countable K]
    (m : Fin N → ℝ) (i j : Fin N) {U : Set (State N d)}
    (ho : IsOpen U) (hne : U.Nonempty) (hf : ∀ x ∈ U, Free x)
    (hc : ∀ k : Fin (r+1), Continuous fun x : U => jets m i j (r+1) x.val k)
    (hp : ∀ x ∈ U, ∃ p : MvPolynomial (Fin (r+1)) K, p ≠ 0 ∧
        MvPolynomial.aeval (jets m i j (r+1) x) p = 0) : Law d m i j r := by
  let _ : BaireSpace U := ho.baireSpace
  let _ : Nonempty U := hne.to_subtype
  let _ : Countable (MvPolynomial (Fin (r+1)) K) := by
    let _ := ctFs (Fin (r+1)) ℕ
    let _ := ctFs (Fin (r+1) →₀ ℕ) K
    exact Function.Injective.countable AddMonoidAlgebra.coeff_injective
  let P := {p : MvPolynomial (Fin (r+1)) K // p ≠ 0}
  let Z : P → Set U := fun p => {x | MvPolynomial.aeval (jets m i j (r+1) x.val) p.val = 0}
  have cont (p : MvPolynomial (Fin (r+1)) K) :
      Continuous fun x : U => MvPolynomial.aeval (jets m i j (r+1) x.val) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C]; exact continuous_const
    | add _ _ h g => simp only [map_add]; exact h.add g
    | mul_X _ a h => simp only [map_mul, MvPolynomial.aeval_X]; exact h.mul (hc a)
  have hz : ∀ p, IsClosed (Z p) := fun p => isClosed_eq (cont p.val) continuous_const
  have hu : ⋃ p, Z p = Set.univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨p,hp',he⟩ := hp x.val x.property
    exact mem_iUnion.mpr ⟨⟨p,hp'⟩,he⟩
  obtain ⟨p,hint⟩ := nonempty_interior_of_iUnion_of_closed hz hu
  refine ⟨MvPolynomial.map (algebraMap K ℝ) p.val, Subtype.val '' interior (Z p), ?_,
    ho.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior, hint.image _, ?_, ?_⟩
  · intro h
    apply p.property
    apply MvPolynomial.map_injective (algebraMap K ℝ) (algebraMap K ℝ).injective
    rw [map_zero, h]
  · rintro _ ⟨x,_,rfl⟩
    exact hf _ x.property
  · rintro _ ⟨x,hx,rfl⟩
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact (show x ∈ Z p from interior_subset hx)

theorem countable_masses (m : Fin N → ℝ) :
    Countable (IntermediateField.adjoin ℚ (range m)) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply (IntermediateField.cardinalMk_adjoin_le ℚ (range m)).trans
  exact max_le (max_le (mk_le_aleph0_iff.mpr inferInstance)
    (mk_le_aleph0_iff.mpr inferInstance)) le_rfl
end NBody
end

/-! ## Existence -/
noncomputable section
namespace NBody
open Set
variable {N n d : ℕ}

theorem gram_parameters (K : Type) [Field K] [Algebra K ℝ] (x : State (n+1) d) :
    ∃ S : Finset ℝ, S.card ≤ order (n+1) d ∧
    ∀ b i j c k l, G b i j c k l x ∈ Algebra.adjoin K (S : Set ℝ) := by
  let e := Fintype.equivFinOfCardEq (α := Bool × Fin n) (n := 2*n) (by simp)
  let v (a : Fin (2*n)) := rel (e.symm a).1 0 (e.symm a).2.succ x
  obtain ⟨S,hs,h⟩ := compress K v
  let B := Algebra.adjoin K (S : Set ℝ)
  have he (b : Bool) (i : Fin n) : v (e (b,i)) = rel b 0 i.succ x := by simp [v]
  have h0 (b : Bool) : rel b 0 0 x = 0 := by simp [rel]
  have hb (b i c k) : ip (rel b 0 i x) (rel c 0 k x) ∈ B := by
    cases i using Fin.cases with
    | zero => simp [h0, ip]
    | succ i =>
      cases k using Fin.cases with
      | zero => simp [h0, ip]
      | succ k =>
        rw [← he, ← he]
        exact h B (fun _ ha => Algebra.subset_adjoin ha) _ _
  have hr (b i j) : rel b i j x = rel b 0 j x - rel b 0 i x := by
    simp [rel]
  refine ⟨S, hs, ?_⟩
  intro b i j c k l
  unfold G
  rw [hr b i j, hr c k l, ip_sub, flip_ip (rel b 0 j x), ip_sub,
    flip_ip (rel b 0 i x), ip_sub]
  exact B.sub_mem (B.sub_mem (hb _ _ _ _) (hb _ _ _ _)) (B.sub_mem (hb _ _ _ _) (hb _ _ _ _))

theorem Gen.alg {m : Fin N → ℝ} {x : State N d} (hx : Free x)
    {K : Type} [Field K] [Algebra K ℝ] (B : Subalgebra K ℝ)
    (hm : ∀ i, m i ∈ B) (hg : ∀ b i j c k l, G b i j c k l x ∈ B)
    {f : State N d → ℝ} (hf : Gen m f) : IsAlgebraic B (f x) := by
  have ha (a : ℝ) (h : a ∈ B) : IsAlgebraic B a :=
    isAlgebraic_algebraMap (R := B) (A := ℝ) ⟨a,h⟩
  induction hf with
  | zero => exact ha _ B.zero_mem
  | one => exact ha _ B.one_mem
  | mass i => exact ha _ (hm i)
  | gram b i j c k l => exact ha _ (hg _ _ _ _ _ _)
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | inv _ _ u => exact IsAlgebraic.inv_iff.mpr u
  | sqrt _ h u =>
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rwa [Real.sq_sqrt (h x hx).le]
  | agree _ h u => rwa [h x hx]

theorem law_bound (hd : 1 ≤ d) (m : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    Law d m i j (order (n+1) d) := by
  let K := IntermediateField.adjoin ℚ (range m)
  let _ : Countable K := countable_masses m
  apply shared_law K m i j free_open (free_inhabited hd) (fun _ h => h)
  · intro k
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((obs_gen m i j k.val).stable.1 x.val x.property).continuousAt.comp
      continuous_subtype_val.continuousAt
  intro x hx
  obtain ⟨S,hs,hg⟩ := gram_parameters K x
  apply dependence K S hs
  intro a
  let B := Algebra.adjoin K (S : Set ℝ)
  have hm (i) : m i ∈ B := by
    have hi : m i ∈ K := IntermediateField.subset_adjoin ℚ _ (mem_range_self i)
    exact B.algebraMap_mem (⟨m i,hi⟩ : K)
  exact (obs_gen m i j a.val).alg hx B hm hg

/-- An unconditional polynomial upper bound, for the Lie derivatives in Target. -/
theorem existence : ExistenceClaim := by
  intro n d hn hd m _ i j _
  cases n with
  | zero => omega
  | succ n => exact law_bound hd m i j

theorem three_bounds (m : Fin 3 → ℝ) (i j : Fin 3) :
    Law 2 m i j 7 ∧ Law 3 m i j 9 ∧ Law 4 m i j 10 :=
  ⟨law_bound (d:=2) (by decide) m i j, law_bound (d:=3) (by decide) m i j,
    law_bound (d:=4) (by decide) m i j⟩
end NBody
end

/-! ## Matrices -/
noncomputable section
namespace NBody
open Matrix

def B2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-169917/2000000, 1080321/2000000, -9759/100000, 216/3125;
    19178823/200000000, 22717767/25000000, -197017/1000000, 843121/1000000;
    2615398461/40000000000, 29502056877/40000000000, 25121469/400000000, 30426963/25000000;
    -792439017789/4000000000000, 39180306111/125000000000, 403726737/10000000000, 9102190959/10000000000]

def C2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2073860347674543459311628800/912603847238061670112669283, 315928114598466812616320000/304201282412687223370889761, 1522331745624676469811200000/912603847238061670112669283, -2755983626038266993920000000/912603847238061670112669283;
    98492031868180589231490400/43457326058955317624412823, -40226989678566683423680000/43457326058955317624412823, 164635591240867893411200000/130371978176865952873238469, -43597228658771584640000000/43457326058955317624412823;
    2984327965940713209428408200/912603847238061670112669283, -1663975036484549580107280000/304201282412687223370889761, 1618200098367042527594400000/304201282412687223370889761, -2093902017367460425120000000/912603847238061670112669283;
    -185142319139119156804409000/130371978176865952873238469, 34219309940212843475800000/43457326058955317624412823, -13373593589937882708000000/43457326058955317624412823, 115846942547126302400000000/130371978176865952873238469]

set_option maxHeartbeats 6000000 in
theorem cert2 : B2 * C2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B2,C2,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

end NBody
end

/-! ## Transfer -/
noncomputable section
namespace NBody
open Matrix Filter Set
open scoped Topology
variable {n : ℕ}

def baseMinor : Matrix (Fin 3) (Fin 3) ℝ := !![6,0,0; 2,6,0; 0,4,8]

theorem base_det : baseMinor.det = 288 := by
  norm_num [baseMinor,det_fin_three]

end NBody
end

/-! ## Density -/
noncomputable section
namespace NBody
open Filter Set Matrix
open scoped ContDiff Topology
variable {N d r : ℕ}

theorem cd_field (m : Fin N → ℝ) {x : State N d} (hx : Free x) :
    ContDiffAt ℝ ω (field m) x := by
  unfold field
  apply ContDiffAt.prodMk contDiffAt_snd
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro a
  apply ContDiffAt.sum
  intro j _
  by_cases h : i = j
  · simp only [ite_eq_left h]; exact contDiffAt_const
  simp only [ite_eq_right h]
  have hr : ContDiffAt ℝ ω (fun y : State N d => dist2 y.1 i j) x := by
    unfold dist2
    apply ContDiffAt.sum
    intro b _
    fun_prop
  have hn := hx i j h
  exact ContDiffAt.div (by fun_prop) ((hr.sqrt hn.ne').pow 3)
    (pow_ne_zero _ (Real.sqrt_pos.mpr hn).ne')

theorem cd_obs (m : Fin N → ℝ) (i j : Fin N) (k : ℕ) {x : State N d} (hx : Free x) :
    ContDiffAt ℝ ω (obs m i j k) x := by
  induction k with
  | zero =>
    rw [obs]
    unfold dist2
    apply ContDiffAt.sum
    intro b _
    fun_prop
  | succ k h =>
    rw [obs]
    exact (h.fderiv_right (by simp)).clm_apply (cd_field m hx)

theorem cd_jets (m : Fin N → ℝ) (i j : Fin N) (r : ℕ) {x : State N d} (hx : Free x) :
    ContDiffAt ℝ ω (jets m i j r) x :=
  contDiffAt_pi.mpr fun k => cd_obs m i j k.val hx

def area (x y : State N 2) (i j : Fin N) :=
  (x.1 j 0 - x.1 i 0) * (y.1 j 1 - y.1 i 1) -
  (x.1 j 1 - x.1 i 1) * (y.1 j 0 - y.1 i 0)

def rot (x : State N 2) : State N 2 :=
  (fun i a => if a = 0 then -x.1 i 1 else x.1 i 0, 0)

theorem free_line {x : State N 2} (hx : Free x)
    {U : Set (State N 2)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ t : ℝ, Free (x + t • (y-x)) := by
  obtain ⟨z,hz⟩ := hne
  let L := fun t : ℝ => z + t • rot x
  have hc : Continuous L := by unfold L; fun_prop
  let bad (p : Fin N × Fin N) := -area x z p.1 p.2 / dist2 x.1 p.1 p.2
  have hd : Dense (range bad)ᶜ := by
    apply dense_iff_inter_open.mpr
    intro V hv hn
    obtain ⟨a,b,hab,hs⟩ := hv.exists_Ioo_subset hn
    by_contra h
    exact (Set.Ioo_infinite hab) ((finite_range bad).subset (fun v hv => by
      by_contra hn
      exact h ⟨v,hs hv,hn⟩))
  obtain ⟨u,hu,hn⟩ := hd.inter_open_nonempty (L ⁻¹' U) (ho.preimage hc)
    ⟨0,by simpa [L] using hz⟩
  have he (i j : Fin N) (h : i ≠ j) : area x (L u) i j ≠ 0 := by
    intro he
    apply hn
    refine ⟨(i,j),?_⟩
    apply (div_eq_iff (hx i j h).ne').mpr
    simp [area,L,rot,dist2,Fin.sum_univ_succ] at he ⊢
    linear_combination -he
  refine ⟨L u,hu,?_⟩
  intro t i j h
  by_cases ht : t = 0
  · subst t; simpa using hx i j h
  let y := x + t • (L u - x)
  have hnz : y.1 j 0 - y.1 i 0 ≠ 0 ∨ y.1 j 1 - y.1 i 1 ≠ 0 := by
    by_contra! h0
    have hz' : t * area x (L u) i j = 0 := by
      obtain ⟨h1,h2⟩ := h0
      simp [y] at h1 h2
      unfold area
      linear_combination (x.1 j 0-x.1 i 0)*h2 - (x.1 j 1-x.1 i 1)*h1
    exact (mul_ne_zero ht (he i j h)) hz'
  change 0 < dist2 y.1 i j
  simp only [dist2,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rcases hnz with h1|h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

theorem analytic_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin r) (Fin r) ℝ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ω (fun y => A y i j) x) :
    ContDiffAt ℝ ω (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod (fun i _ => h (σ i) i))

def columns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] (Fin r → ℝ)) (v : Fin r → E) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => A (v j) i

theorem onto_columns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] (Fin r → ℝ)} {v : Fin r → E}
    (h : (columns A v).det ≠ 0) : Function.Surjective A := by
  intro b
  let M := columns A v
  let c := M⁻¹ *ᵥ b
  refine ⟨∑ j, c j • v j, ?_⟩
  have he : M *ᵥ c = b := by
    unfold c
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]
  refine Eq.trans ?_ he
  ext i
  simp [M,columns,mulVec,dotProduct,Finset.sum_apply,mul_comm]

theorem basis_columns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] (Fin r → ℝ)} (h : Function.Surjective A) :
    ∃ v, columns A v = 1 := by
  choose v hv using (fun j => h (fun i => if i = j then 1 else 0))
  exact ⟨v,by ext i j; simp [columns,hv,Matrix.one_apply]⟩

theorem planar_density {m : Fin N → ℝ} {i j : Fin N} {x : State N 2} (hx : Free x)
    (hs : Function.Surjective (fderiv ℝ (jets m i j r) x)) : Full 2 m i j r := by
  obtain ⟨v,hv⟩ := basis_columns hs
  intro U ho hn _
  obtain ⟨y,hy,hfree⟩ := free_line hx ho hn
  let L := fun t : ℝ => x + t • (y-x)
  let J := jets (d:=2) m i j r
  let D := fun t => (columns (fderiv ℝ J (L t)) v).det
  have hc : ContDiff ℝ ω L := by unfold L; fun_prop
  have hd : AnalyticOnNhd ℝ D univ := by
    intro t _
    apply ContDiffAt.analyticAt
    apply analytic_det
    intro a b
    have hh : ContDiffAt ℝ ω (fun t => fderiv ℝ J (L t)) t :=
      ((cd_jets m i j r (hfree t)).fderiv_right (by simp)).comp t hc.contDiffAt
    exact contDiffAt_pi.mp (hh.clm_apply (contDiffAt_const (c:=v b))) a
  have he : ∃ t, L t ∈ U ∧ D t ≠ 0 := by
    by_contra! h
    have h1 : L 1 ∈ U := by simpa [L] using hy
    have eq : D = fun _ => 0 :=
      hd.eq_of_eventuallyEq (fun _ _ => analyticAt_const)
        (eventually_of_mem ((ho.preimage hc.continuous).mem_nhds h1) h)
    have h0 := congrFun eq 0
    simp [D,L,J,hv] at h0
  obtain ⟨t,ht,hd⟩ := he
  exact ⟨L t,ht,_,(cd_jets m i j r (hfree t)).hasStrictFDerivAt (by simp),
    onto_columns hd⟩
end NBody
end

/-! ## Scaling -/
noncomputable section
namespace NBody
open Filter Set Matrix
open scoped ContDiff Topology
variable {N d : ℕ}

def vf (m : Fin N → ℝ) (e : ℝ) (x : State N d) : State N d := (x.2, e • (field m x).2)
def step (m : Fin N → ℝ) (e : ℝ) (f : State N d → ℝ) (x : State N d) :=
  fderiv ℝ f x (vf m e x)
def forceDot (m : Fin N → ℝ) (i j : Fin N) (b : Bool) (x : State N d) :=
  ip (rel true i j (field m x)) (rel b i j x)

def normJet (m : Fin N → ℝ) (i j : Fin N) : ℕ → ℝ → State N d → ℝ
  | 0, _, x => dist2 x.1 i j
  | 1, _, x => 2 * G true i j false i j x
  | 2, e, x => 2 * G true i j true i j x + e * (2 * forceDot m i j false x)
  | 3, e, x => 4 * forceDot m i j true x + 2 * step m e (forceDot m i j false) x
  | k+4, e, x => step m e (normJet m i j (k+3) e) x

theorem cd_dot (m : Fin N → ℝ) (i j : Fin N) (b : Bool) {x : State N d}
    (hx : Free x) : ContDiffAt ℝ ω (forceDot m i j b) x := by
  have h := cd_field m hx
  unfold forceDot ip
  apply ContDiffAt.sum
  intro a _
  simp only [← compRel_eq]
  exact ((compRel true i j a).contDiff.contDiffAt.comp x h).mul
    (compRel b i j a).contDiff.contDiffAt

theorem cd_step (m : Fin N → ℝ) (f : ℝ → State N d → ℝ)
    {e : ℝ} {x : State N d} (hx : Free x)
    (h : ContDiffAt ℝ ω (Function.uncurry f) (e,x)) :
    ContDiffAt ℝ ω (fun p : ℝ × State N d => step m p.1 (f p.1) p.2) (e,x) := by
  have hd : ContDiffAt ℝ ω (fun p : ℝ × State N d => fderiv ℝ (f p.1) p.2) (e,x) := by
    refine ContDiffAt.fderiv (f := fun p : ℝ × State N d => f p.1) (g:=Prod.snd) (n:=ω) ?_ contDiffAt_snd (by simp)
    exact h.comp (f:=fun p : (ℝ × State N d) × State N d => (p.1.1,p.2)) ((e,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hd.clm_apply (contDiffAt_snd.snd.prodMk
    (contDiffAt_fst.smul ((cd_field m hx).comp (e,x) contDiffAt_snd).snd))

theorem cd_norm (m : Fin N → ℝ) (i j : Fin N) (k : ℕ) {e : ℝ} {x : State N d}
    (hx : Free x) : ContDiffAt ℝ ω (Function.uncurry (normJet (d:=d) m i j k)) (e,x) := by
  have hg (b) : ContDiffAt ℝ ω (fun p : ℝ × State N d => G true i j b i j p.2) (e,x) := by
    unfold G ip
    apply ContDiffAt.sum
    intro a _
    simp only [← compRel_eq]
    fun_prop
  have hf (b) := (cd_dot m i j b hx).comp (e,x) (contDiffAt_snd (𝕜 := ℝ))
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact (cd_obs m i j 0 hx).comp (e,x) contDiffAt_snd
    | 1 => exact contDiffAt_const.mul (hg false)
    | 2 => exact (contDiffAt_const.mul (hg true)).add (contDiffAt_fst.mul (contDiffAt_const.mul (hf false)))
    | 3 =>
      have h := cd_step m (fun _ => forceDot m i j false) (e:=e) hx (hf false)
      exact (contDiffAt_const.mul (hf true)).add (contDiffAt_const.mul h)
    | n+4 => exact cd_step m (normJet m i j (n+3)) hx (ih (n+3) (by omega))

theorem norm_diff (m : Fin N → ℝ) (i j : Fin N) (k : ℕ) (e : ℝ) {x : State N d}
    (hx : Free x) : DifferentiableAt ℝ (normJet m i j k e) x :=
  ((cd_norm m i j k (e:=e) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by simp)

theorem step_scale (m : Fin N → ℝ) (i j : Fin N) (k : ℕ) (e : ℝ)
    {x : State N d} (hx : Free x) :
    step m e (normJet m i j k e) x =
      (if k = 2 then e else 1) * normJet m i j (k+1) e x := by
  have hv : rel true i j (vf m e x) = e • rel true i j (field m x) := by
    simp [rel,vf,smul_sub]
  have hs (b : Bool) : ip (rel true i j (vf m e x)) (rel b i j x) =
      e * forceDot m i j b x := by
    simp [hv,ip,forceDot,Finset.mul_sum,mul_assoc]
  have hp : rel false i j (vf m e x) = rel true i j x := rfl
  match k with
  | 0 =>
    unfold step
    simp only [show normJet (d:=d) m i j 0 e = G false i j false i j from dist_as_G i j,
      (G_rule false i j false i j x).2, hp]
    simp [normJet,G,two_mul]
  | 1 =>
    have h := ((G_rule true i j false i j x).1.hasFDerivAt.const_mul 2).fderiv
    unfold step
    rw [show fderiv ℝ (normJet m i j 1 e) x = _ from h]
    simp only [_root_.smul_apply, smul_eq_mul,
      (G_rule true i j false i j x).2, hp, hs]
    norm_num [normJet]
    unfold G
    ring
  | 2 =>
    have h := (((G_rule true i j true i j x).1.hasFDerivAt.const_mul 2).add
      ((((cd_dot m i j false hx).differentiableAt (by simp)).hasFDerivAt.const_mul 2).const_mul e)).fderiv
    unfold step
    rw [show fderiv ℝ (normJet m i j 2 e) x = _ from h]
    simp only [_root_.add_apply,_root_.smul_apply, smul_eq_mul,
      (G_rule true i j true i j x).2, hs, ite_true, normJet, step]
    ring
  | n+3 => rw [ite_eq_right (by omega),one_mul]; rfl

def boost (V : ℝ) : State N d →L[ℝ] State N d :=
  (ContinuousLinearMap.fst ℝ _ _).prod (V • ContinuousLinearMap.snd ℝ _ _)

def weight (V e : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => weight V e k * V * (if k = 2 then e else 1)

theorem weight_ne {V e : ℝ} (hv : V ≠ 0) (he : e ≠ 0) (k : ℕ) :
    weight V e k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k h => exact mul_ne_zero (mul_ne_zero h hv) (by split <;> simp [he])

theorem boost_vf (m : Fin N → ℝ) {V e : ℝ} (h : V*V*e = 1) (x : State N d) :
    field m (boost V x) = V • boost V (vf m e x) := by
  change (V • x.2, (field m x).2) = (V • x.2, V • V • e • (field m x).2)
  rw [smul_smul, smul_smul,h,one_smul]

theorem boost_deriv (m : Fin N → ℝ) (i j : Fin N) {V e : ℝ} (k : ℕ) (x : State N d)
    (hx : Free x)
    (h : ∀ y : State N d, Free y →
      obs m i j k (boost V y) = weight V e k * normJet m i j k e y)
    (z : State N d) :
    fderiv ℝ (obs m i j k) (boost V x) (boost V z) =
    weight V e k * fderiv ℝ (normJet m i j k e) x z := by
  have hc : obs m i j k ∘ boost V =ᶠ[𝓝 x] fun y => weight V e k * normJet m i j k e y :=
    eventually_of_mem (free_open.mem_nhds hx) h
  have hl := ((cd_obs m i j k (show Free (boost V x) from hx)).differentiableAt
    (by simp)).hasFDerivAt.comp x (boost V).hasFDerivAt
  have hr := (norm_diff m i j k e hx).hasFDerivAt.const_mul (weight V e k)
  exact DFunLike.congr_fun (hl.fderiv.symm.trans (hc.fderiv_eq.trans hr.fderiv)) z

theorem boost_obs (m : Fin N → ℝ) (i j : Fin N) {V e : ℝ} (h : V*V*e = 1)
    (k : ℕ) (x : State N d) (hx : Free x) :
    obs m i j k (boost V x) = weight V e k * normJet m i j k e x := by
  induction k generalizing x with
  | zero => rw [weight,one_mul]; rfl
  | succ k ih =>
    simp only [obs]
    rw [boost_vf m h,map_smul,smul_eq_mul,boost_deriv m i j k x hx ih,weight]
    change V * (weight V e k * step m e (normJet m i j k e) x) = _
    rw [step_scale m i j k e hx]
    ring

variable {r : ℕ}
def jetsN (m : Fin N → ℝ) (i j : Fin N) (r : ℕ) (e : ℝ) (x : State N d) :
    Fin r → ℝ := fun k => normJet m i j k.val e x

theorem rowN (m : Fin N → ℝ) (i j : Fin N) (e : ℝ) {x : State N d} (hx : Free x)
    (v : State N d) (k : Fin r) :
    fderiv ℝ (jetsN m i j r e) x v k = fderiv ℝ (normJet m i j k.val e) x v := by
  unfold jetsN
  rw [fderiv_pi (φ:=fun a : Fin r => normJet m i j a.val e)
    (fun a => norm_diff m i j a.val e hx)]
  rfl

theorem lift_rank (m : Fin N → ℝ) (i j : Fin N) (r : ℕ) {x : State N 2} (hx : Free x)
    {e : ℝ} (he : 0 < e) (h : Function.Surjective (fderiv ℝ (jetsN m i j r e) x)) :
    Full 2 m i j r := by
  let V := (Real.sqrt e)⁻¹
  have hv : V ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr he).ne'
  have hvv : V*V*e = 1 := by
    unfold V
    rw [← pow_two, inv_pow,Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne']
  apply planar_density (x := boost V x) (show Free (boost V x) from hx)
  intro b
  obtain ⟨v,hv'⟩ := h (fun k => b k / weight V e k.val)
  refine ⟨boost V v,?_⟩
  ext k
  unfold jets
  rw [fderiv_pi (φ:=fun a : Fin r => obs (d:=2) m i j a.val)
    (fun a => (cd_obs m i j a.val (show Free (boost V x) from hx)).differentiableAt (by simp))]
  change fderiv ℝ (obs m i j k.val) (boost V x) (boost V v) = _
  rw [boost_deriv m i j k.val x hx (boost_obs m i j hvv _), ← rowN m i j e hx v k]
  rw [hv']
  exact mul_div_cancel₀ _ (weight_ne hv he.ne' _)

theorem rank_zero (m : Fin N → ℝ) (i j : Fin N) (r : ℕ) {x : State N 2} (hx : Free x)
    (hs : Function.Surjective (fderiv ℝ (jetsN m i j r 0) x)) : Full 2 m i j r := by
  obtain ⟨v,hv⟩ := basis_columns hs
  let M := fun e => columns (fderiv ℝ (jetsN m i j r e) x) v
  have hc : ContDiffAt ℝ ω (Function.uncurry (jetsN m i j r)) (0,x) :=
    contDiffAt_pi.mpr fun k => cd_norm m i j k.val hx
  have hd : ContDiffAt ℝ ω (fun e => fderiv ℝ (jetsN m i j r e) x) 0 :=
    hc.fderiv (g:=fun _ => x) contDiffAt_const (by simp)
  have he : ContDiffAt ℝ ω (fun t => (M t).det) 0 := by
    apply analytic_det
    intro a b
    exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c:=v b))) a
  have h0 : (M 0).det ≠ 0 := by simp [M,hv]
  obtain ⟨e,he,hn⟩ := (eventually_mem_nhdsWithin.and
    ((he.continuousAt.eventually_ne h0).filter_mono (nhdsWithin_le_nhds
      (s:=Set.Ioi (0:ℝ))))).exists
  exact lift_rank m i j r hx he (onto_columns hn)
end NBody
end

/-! ## Coefficients -/
noncomputable section
namespace NBody
namespace Coeff
variable {N d : ℕ}

structure Data where
  p : ℝ
  c : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  w : ℝ
  r : ℝ

def drift (s : Data) : Data := ⟨s.c,0,s.m+s.n,s.w,s.w,0,-s.p*s.r^3⟩

structure R (x z : State N d) (f : State N d → ℝ) (a b : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  val : f x = a
  rate : fderiv ℝ f x z = b

variable {x z : State N d} {f g : State N d → ℝ} {a b c u : ℝ}
theorem R.const (a : ℝ) : R x z (fun _ => a) a 0 :=
  ⟨differentiableAt_const _,rfl,by rw [(hasFDerivAt_const a x (𝕜:=ℝ)).fderiv]; rfl⟩

theorem R.add (hf : R x z f a b) (hg : R x z g c u) :
    R x z (fun y => f y + g y) (a+c) (b+u) :=
  ⟨hf.diff.add hg.diff,by rw [hf.val,hg.val],by
    rw [fderiv_fun_add hf.diff hg.diff, _root_.add_apply, hf.rate,hg.rate]⟩

theorem R.sub (hf : R x z f a b) (hg : R x z g c u) :
    R x z (fun y => f y - g y) (a-c) (b-u) :=
  ⟨hf.diff.sub hg.diff,by rw [hf.val,hg.val],by
    rw [fderiv_fun_sub hf.diff hg.diff, _root_.sub_apply, hf.rate,hg.rate]⟩

theorem R.mul (hf : R x z f a b) (hg : R x z g c u) :
    R x z (fun y => f y * g y) (a*c) (b*c+a*u) :=
  ⟨hf.diff.mul hg.diff,by rw [hf.val,hg.val],by
    rw [fderiv_fun_mul hf.diff hg.diff]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,hf.rate,hg.rate,hf.val,hg.val]
    ring⟩

theorem R.pow (hf : R x z f a b) (k : ℕ) :
    R x z (fun y => f y ^ k) (a^k) (k*a^(k-1)*b) := by
  induction k with
  | zero => simpa using (R.const (x:=x) (z:=z) 1)
  | succ k ih =>
    have he : (↑(k+1) : ℝ)*a^(k+1-1)*b = (↑k*a^(k-1)*b)*a+a^k*b := by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one,Nat.cast_succ]; ring
    rw [he]
    simp only [pow_succ a k,show (fun y => f y ^ (k+1)) = (fun y => f y^k * f y)
      from funext (fun y => pow_succ _ _)]
    exact ih.mul hf

theorem R.rad (hf : R x z f a b) (ha : 0 < a) :
    R x z (fun y => (Real.sqrt (f y))⁻¹) (Real.sqrt a)⁻¹
      (-(b/2) * ((Real.sqrt a)⁻¹)^3) := by
  have hh : 0 < f x := hf.val.symm ▸ ha
  have hs := (Real.sqrt_pos.mpr hh).ne'
  have he := (hasDerivAt_inv hs).comp_hasFDerivAt x (hf.diff.hasFDerivAt.sqrt hh.ne')
  refine ⟨he.differentiableAt,by rw [hf.val],?_⟩
  rw [show fderiv ℝ (fun y => (Real.sqrt (f y))⁻¹) x = _ from he.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,hf.rate,← hf.val]
  field_simp

def geom (i j a b : Fin N) (x : State N d) : Data :=
  ⟨G true a b false a b x, G true a b true a b x,
    G false a b false i j x, G false a b true i j x,
    G true a b false i j x, G true a b true i j x, (Real.sqrt (dist2 x.1 a b))⁻¹⟩

def dg (s : Bool) (a b : Fin N) (t : Bool) (i j : Fin N) (x z : State N d) :=
  ip (rel t i j z) (rel s a b x) + ip (rel s a b z) (rel t i j x)

def tangent (i j a b : Fin N) (x z : State N d) : Data :=
  ⟨dg true a b false a b x z, dg true a b true a b x z,
    dg false a b false i j x z, dg false a b true i j x z,
    dg true a b false i j x z, dg true a b true i j x z,
    -(dg false a b false a b x z/2) * (geom i j a b x).r^3⟩

structure Track (x z : State N d) (g : State N d → Data) (s t : Data) : Prop where
  p : R x z (fun y => (g y).p) s.p t.p
  c : R x z (fun y => (g y).c) s.c t.c
  l : R x z (fun y => (g y).l) s.l t.l
  m : R x z (fun y => (g y).m) s.m t.m
  n : R x z (fun y => (g y).n) s.n t.n
  w : R x z (fun y => (g y).w) s.w t.w
  r : R x z (fun y => (g y).r) s.r t.r

theorem track (i j a b : Fin N) (hab : a ≠ b) (hx : Free x) (z : State N d) :
    Track x z (geom i j a b) (geom i j a b x) (tangent i j a b x z) := by
  have gg (t a b s i j) :
      R x z (G t a b s i j) (G t a b s i j x) (dg t a b s i j x z) :=
    ⟨(G_rule t a b s i j x).1,rfl,(G_rule t a b s i j x).2 z⟩
  refine ⟨gg ..,gg ..,gg ..,gg ..,gg ..,gg ..,?_⟩
  have h : R x z (fun y => dist2 y.1 a b) (dist2 x.1 a b) (dg false a b false a b x z) := by
    have hh := gg false a b false a b
    rw [← dist_as_G] at hh
    exact hh
  exact h.rad (hx a b hab)

theorem track_free (m : Fin N → ℝ) (i j a b : Fin N) (hab : a ≠ b) (hx : Free x) :
    Track x (vf m 0 x) (geom i j a b) (geom i j a b x) (drift (geom i j a b x)) := by
  have h := track i j a b hab hx (vf m 0 x)
  have he : tangent i j a b x (vf m 0 x) = drift (geom i j a b x) := by
    have hz (u v : Fin N) : rel true u v (vf m 0 x) = 0 := by simp [rel,vf]
    have hp (u v : Fin N) : rel false u v (vf m 0 x) = rel true u v x := rfl
    have hi (w : Fin d → ℝ) : ip 0 w = 0 := by simp [ip]
    simp [tangent,dg,drift,geom,G,hp,hz,hi,flip_ip (rel true i j x),add_comm]
  rwa [he] at h

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def y0 (s : Data) : ℝ := (0 + ((1 * s.l) * s.r^3))
def dy0 (s t : Data) : ℝ := (0 + ((0*s.l+1*t.l)*s.r^3+(1 * s.l)*(3*s.r^2*t.r)))

theorem rt0 {g : State N d → Data} {s t : Data} (h : Track x z g s t) :
    R x z (fun y => y0 (g y)) (y0 s) (dy0 s t) :=
  (R.add (R.const 0) (R.mul (R.mul (R.const 1) h.l) (R.pow h.r 3)))

def y1 (s : Data) : ℝ := (0 + ((1 * s.m) * s.r^3))
def dy1 (s t : Data) : ℝ := (0 + ((0*s.m+1*t.m)*s.r^3+(1 * s.m)*(3*s.r^2*t.r)))

theorem rt1 {g : State N d → Data} {s t : Data} (h : Track x z g s t) :
    R x z (fun y => y1 (g y)) (y1 s) (dy1 s t) :=
  (R.add (R.const 0) (R.mul (R.mul (R.const 1) h.m) (R.pow h.r 3)))

def y2 (s : Data) : ℝ := (((0 - (((6 * s.p) * s.l) * s.r^5)) + ((6 * s.m) * s.r^3)) + ((2 * s.n) * s.r^3))
def dy2 (s t : Data) : ℝ := (((0 - (((0*s.p+6*t.p)*s.l+(6 * s.p)*t.l)*s.r^5+((6 * s.p) * s.l)*(5*s.r^4*t.r))) + ((0*s.m+6*t.m)*s.r^3+(6 * s.m)*(3*s.r^2*t.r))) + ((0*s.n+2*t.n)*s.r^3+(2 * s.n)*(3*s.r^2*t.r)))

theorem rt2 {g : State N d → Data} {s t : Data} (h : Track x z g s t) :
    R x z (fun y => y2 (g y)) (y2 s) (dy2 s t) :=
  (R.add (R.add (R.sub (R.const 0) (R.mul (R.mul (R.mul (R.const 6) h.p) h.l) (R.pow h.r 5))) (R.mul (R.mul (R.const 6) h.m) (R.pow h.r 3))) (R.mul (R.mul (R.const 2) h.n) (R.pow h.r 3)))

def y3 (s : Data) : ℝ := (((((0 + (((30 * s.p^2) * s.l) * s.r^7)) - (((24 * s.p) * s.m) * s.r^5)) - (((12 * s.p) * s.n) * s.r^5)) - (((6 * s.c) * s.l) * s.r^5)) + ((8 * s.w) * s.r^3))
def dy3 (s t : Data) : ℝ := (((((0 + (((0*s.p^2+30*(2*s.p^1*t.p))*s.l+(30 * s.p^2)*t.l)*s.r^7+((30 * s.p^2) * s.l)*(7*s.r^6*t.r))) - (((0*s.p+24*t.p)*s.m+(24 * s.p)*t.m)*s.r^5+((24 * s.p) * s.m)*(5*s.r^4*t.r))) - (((0*s.p+12*t.p)*s.n+(12 * s.p)*t.n)*s.r^5+((12 * s.p) * s.n)*(5*s.r^4*t.r))) - (((0*s.c+6*t.c)*s.l+(6 * s.c)*t.l)*s.r^5+((6 * s.c) * s.l)*(5*s.r^4*t.r))) + ((0*s.w+8*t.w)*s.r^3+(8 * s.w)*(3*s.r^2*t.r)))

theorem rt3 {g : State N d → Data} {s t : Data} (h : Track x z g s t) :
    R x z (fun y => y3 (g y)) (y3 s) (dy3 s t) :=
  (R.add (R.sub (R.sub (R.sub (R.add (R.const 0) (R.mul (R.mul (R.mul (R.const 30) (R.pow h.p 2)) h.l) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.const 24) h.p) h.m) (R.pow h.r 5))) (R.mul (R.mul (R.mul (R.const 12) h.p) h.n) (R.pow h.r 5))) (R.mul (R.mul (R.mul (R.const 6) h.c) h.l) (R.pow h.r 5))) (R.mul (R.mul (R.const 8) h.w) (R.pow h.r 3)))

def y4 (s : Data) : ℝ := (((((((0 - (((210 * s.p^3) * s.l) * s.r^9)) + (((150 * s.p^2) * s.m) * s.r^7)) + (((90 * s.p^2) * s.n) * s.r^7)) + ((((90 * s.p) * s.c) * s.l) * s.r^7)) - (((60 * s.p) * s.w) * s.r^5)) - (((30 * s.c) * s.m) * s.r^5)) - (((18 * s.c) * s.n) * s.r^5))
def dy4 (s t : Data) : ℝ := (((((((0 - (((0*s.p^3+210*(3*s.p^2*t.p))*s.l+(210 * s.p^3)*t.l)*s.r^9+((210 * s.p^3) * s.l)*(9*s.r^8*t.r))) + (((0*s.p^2+150*(2*s.p^1*t.p))*s.m+(150 * s.p^2)*t.m)*s.r^7+((150 * s.p^2) * s.m)*(7*s.r^6*t.r))) + (((0*s.p^2+90*(2*s.p^1*t.p))*s.n+(90 * s.p^2)*t.n)*s.r^7+((90 * s.p^2) * s.n)*(7*s.r^6*t.r))) + ((((0*s.p+90*t.p)*s.c+(90 * s.p)*t.c)*s.l+((90 * s.p) * s.c)*t.l)*s.r^7+(((90 * s.p) * s.c) * s.l)*(7*s.r^6*t.r))) - (((0*s.p+60*t.p)*s.w+(60 * s.p)*t.w)*s.r^5+((60 * s.p) * s.w)*(5*s.r^4*t.r))) - (((0*s.c+30*t.c)*s.m+(30 * s.c)*t.m)*s.r^5+((30 * s.c) * s.m)*(5*s.r^4*t.r))) - (((0*s.c+18*t.c)*s.n+(18 * s.c)*t.n)*s.r^5+((18 * s.c) * s.n)*(5*s.r^4*t.r)))

theorem rt4 {g : State N d → Data} {s t : Data} (h : Track x z g s t) :
    R x z (fun y => y4 (g y)) (y4 s) (dy4 s t) :=
  (R.sub (R.sub (R.sub (R.add (R.add (R.add (R.sub (R.const 0) (R.mul (R.mul (R.mul (R.const 210) (R.pow h.p 3)) h.l) (R.pow h.r 9))) (R.mul (R.mul (R.mul (R.const 150) (R.pow h.p 2)) h.m) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.const 90) (R.pow h.p 2)) h.n) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.mul (R.const 90) h.p) h.c) h.l) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.const 60) h.p) h.w) (R.pow h.r 5))) (R.mul (R.mul (R.mul (R.const 30) h.c) h.m) (R.pow h.r 5))) (R.mul (R.mul (R.mul (R.const 18) h.c) h.n) (R.pow h.r 5)))

def y5 (s : Data) : ℝ := (((((((((0 + (((1890 * s.p^4) * s.l) * s.r^11)) - (((1260 * s.p^3) * s.m) * s.r^9)) - (((840 * s.p^3) * s.n) * s.r^9)) - ((((1260 * s.p^2) * s.c) * s.l) * s.r^9)) + (((540 * s.p^2) * s.w) * s.r^7)) + ((((540 * s.p) * s.c) * s.m) * s.r^7)) + ((((360 * s.p) * s.c) * s.n) * s.r^7)) + (((90 * s.c^2) * s.l) * s.r^7)) - (((108 * s.c) * s.w) * s.r^5))
def dy5 (s t : Data) : ℝ := (((((((((0 + (((0*s.p^4+1890*(4*s.p^3*t.p))*s.l+(1890 * s.p^4)*t.l)*s.r^11+((1890 * s.p^4) * s.l)*(11*s.r^10*t.r))) - (((0*s.p^3+1260*(3*s.p^2*t.p))*s.m+(1260 * s.p^3)*t.m)*s.r^9+((1260 * s.p^3) * s.m)*(9*s.r^8*t.r))) - (((0*s.p^3+840*(3*s.p^2*t.p))*s.n+(840 * s.p^3)*t.n)*s.r^9+((840 * s.p^3) * s.n)*(9*s.r^8*t.r))) - ((((0*s.p^2+1260*(2*s.p^1*t.p))*s.c+(1260 * s.p^2)*t.c)*s.l+((1260 * s.p^2) * s.c)*t.l)*s.r^9+(((1260 * s.p^2) * s.c) * s.l)*(9*s.r^8*t.r))) + (((0*s.p^2+540*(2*s.p^1*t.p))*s.w+(540 * s.p^2)*t.w)*s.r^7+((540 * s.p^2) * s.w)*(7*s.r^6*t.r))) + ((((0*s.p+540*t.p)*s.c+(540 * s.p)*t.c)*s.m+((540 * s.p) * s.c)*t.m)*s.r^7+(((540 * s.p) * s.c) * s.m)*(7*s.r^6*t.r))) + ((((0*s.p+360*t.p)*s.c+(360 * s.p)*t.c)*s.n+((360 * s.p) * s.c)*t.n)*s.r^7+(((360 * s.p) * s.c) * s.n)*(7*s.r^6*t.r))) + (((0*s.c^2+90*(2*s.c^1*t.c))*s.l+(90 * s.c^2)*t.l)*s.r^7+((90 * s.c^2) * s.l)*(7*s.r^6*t.r))) - (((0*s.c+108*t.c)*s.w+(108 * s.c)*t.w)*s.r^5+((108 * s.c) * s.w)*(5*s.r^4*t.r)))

theorem rt5 {g : State N d → Data} {s t : Data} (h : Track x z g s t) :
    R x z (fun y => y5 (g y)) (y5 s) (dy5 s t) :=
  (R.sub (R.add (R.add (R.add (R.add (R.sub (R.sub (R.sub (R.add (R.const 0) (R.mul (R.mul (R.mul (R.const 1890) (R.pow h.p 4)) h.l) (R.pow h.r 11))) (R.mul (R.mul (R.mul (R.const 1260) (R.pow h.p 3)) h.m) (R.pow h.r 9))) (R.mul (R.mul (R.mul (R.const 840) (R.pow h.p 3)) h.n) (R.pow h.r 9))) (R.mul (R.mul (R.mul (R.mul (R.const 1260) (R.pow h.p 2)) h.c) h.l) (R.pow h.r 9))) (R.mul (R.mul (R.mul (R.const 540) (R.pow h.p 2)) h.w) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.mul (R.const 540) h.p) h.c) h.m) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.mul (R.const 360) h.p) h.c) h.n) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.const 90) (R.pow h.c 2)) h.l) (R.pow h.r 7))) (R.mul (R.mul (R.mul (R.const 108) h.c) h.w) (R.pow h.r 5)))

def Y : ℕ → Data → ℝ
  | 0 => y0
  | 1 => y1
  | 2 => y2
  | 3 => y3
  | 4 => y4
  | _ => y5

def DY : ℕ → Data → Data → ℝ
  | 0 => dy0
  | 1 => dy1
  | 2 => dy2
  | 3 => dy3
  | 4 => dy4
  | _ => dy5

theorem rt {g : State N d → Data} {s t : Data} (h : Track x z g s t) (k : ℕ) :
    R x z (fun y => Y k (g y)) (Y k s) (DY k s t) := by
  match k with
  | 0 => exact rt0 h
  | 1 => exact rt1 h
  | 2 => exact rt2 h
  | 3 => exact rt3 h
  | 4 => exact rt4 h
  | _+5 => exact rt5 h

theorem drift0 (s : Data) : 4*Y 1 s + 2*DY 0 s (drift s) = Y 2 s := by
  simp only [Y,DY,dy0,y1,y2,drift]
  ring

theorem drift_next (s : Data) (k : ℕ) (hk : k < 3) :
    DY (k+2) s (drift s) = Y (k+3) s := by
  have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases he with rfl|rfl|rfl <;> norm_num [DY,Y,drift,dy2,dy3,dy4,y3,y4,y5] <;> ring
end Coeff
end NBody
end

/-! ## Three -/
noncomputable section
namespace NBody.Coeff
open Filter Set
open scoped Topology
abbrev Idx := Fin 3
abbrev St := State 3 2
abbrev Mass := Fin 3 → ℝ
structure Labels (i j a : Idx) : Prop where
  ij : i ≠ j
  ia : i ≠ a
  ja : j ≠ a
variable {i j a : Idx} {x : St}

theorem three_sum {E : Type} [AddCommMonoid E] (h : Labels i j a) (f : Idx → E) :
    ∑ k, f k = f i + (f j + f a) := by
  have he : ({i,j,a} : Finset Idx) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h.ij,h.ia,h.ja])
  rw [← he]
  simp [h.ij,h.ia,h.ja]

theorem acc_eq (m : Mass) (h : Labels i j a) (x : St) (d : Fin 2) :
    (field m x).2 i d =
    m j * rel false i j x d * (Real.sqrt (dist2 x.1 i j))⁻¹^3 +
    m a * rel false i a x d * (Real.sqrt (dist2 x.1 i a))⁻¹^3 := by
  simp [field, three_sum h, h.ij,h.ia,rel,div_eq_mul_inv,inv_pow]

def mix (m : Mass) (i j a : Idx) (f : Idx → Idx → ℝ) :=
  (m i * f j i + m a * f j a) - (m j * f i j + m a * f i a)

def combined (m : Mass) (i j a : Idx) (k : ℕ) (x : St) :=
  mix m i j a (fun u v => Y k (geom i j u v x))

theorem dot_eq (m : Mass) (h : Labels i j a) (b : Bool) (x : St) :
    forceDot m i j b x = combined m i j a (if b then 1 else 0) x := by
  have h' : Labels j i a := ⟨h.ij.symm,h.ja,h.ia⟩
  have he (u v : Idx) : Y (if b then 1 else 0) (geom i j u v x) =
      ip (rel false u v x) (rel b i j x) * ((Real.sqrt (dist2 x.1 u v))⁻¹)^3 := by
    cases b <;> simp [Y,geom,y0,y1,G]
  simp only [forceDot, combined,mix,he,ip,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  change ((field m x).2 j d - (field m x).2 i d) * rel b i j x d = _
  rw [acc_eq m h',acc_eq m h]
  ring

theorem mix_rate (m : Mass) (h : Labels i j a) (_hx : Free x) (z : St)
    (k : ℕ) (t : Idx → Idx → Data)
    (ht : ∀ u v, u ≠ v → Track x z (geom i j u v) (geom i j u v x) (t u v)) :
    fderiv ℝ (combined m i j a k) x z =
    mix m i j a (fun u v => DY k (geom i j u v x) (t u v)) := by
  have r (u v) (hu : u ≠ v) (w : Idx) := (R.const (m w)).mul (rt (ht u v hu) k)
  have he := ((r j i h.ij.symm i).add (r j a h.ja a)).sub ((r i j h.ij j).add (r i a h.ia a))
  have hr := he.rate
  simp only [zero_mul,zero_add] at hr
  exact hr

theorem mix_step (m : Mass) (h : Labels i j a) (hx : Free x) (k : ℕ) :
    step m 0 (combined m i j a k) x =
    mix m i j a (fun u v => DY k (geom i j u v x) (drift (geom i j u v x))) :=
  mix_rate m h hx _ k _ (fun u v huv => track_free m i j u v huv hx)

theorem normalized_eq (m : Mass) (h : Labels i j a) (k : ℕ) (hk : k < 4)
    (hx : Free x) : normJet m i j (k+3) 0 x = combined m i j a (k+2) x := by
  induction k generalizing x with
  | zero =>
    have h1 : forceDot (d:=2) m i j false = combined m i j a 0 :=
      funext (dot_eq m h false)
    change 4*forceDot m i j true x + 2*step m 0 (forceDot m i j false) x = combined m i j a 2 x
    rw [dot_eq m h true, h1,mix_step m h hx]
    simp only [combined,mix,ite_true,← drift0]
    ring
  | succ k ih =>
    have he : normJet m i j (k+3) 0 =ᶠ[𝓝 x] combined m i j a (k+2) :=
      eventually_of_mem (free_open.mem_nhds hx) (fun _ hy => ih (by omega) hy)
    change fderiv ℝ (normJet m i j (k+3) 0) x (vf m 0 x) = combined m i j a (k+3) x
    rw [he.fderiv_eq]
    change step m 0 (combined m i j a (k+2)) x = _
    rw [mix_step m h hx]
    simp only [drift_next _ k (show k < 3 by omega),combined]

theorem normalized_rate (m : Mass) (h : Labels i j a) (k : ℕ) (hk : k < 4)
    (hx : Free x) (z : St) :
    fderiv ℝ (normJet m i j (k+3) 0) x z =
    mix m i j a (fun u v => DY (k+2) (geom i j u v x) (tangent i j u v x z)) := by
  have he : normJet m i j (k+3) 0 =ᶠ[𝓝 x] combined m i j a (k+2) :=
    eventually_of_mem (free_open.mem_nhds hx) (fun _ hy => normalized_eq m h k hk hy)
  rw [he.fderiv_eq]
  exact mix_rate m h hx z (k+2) _ (fun u v huv => track i j u v huv hx z)
end NBody.Coeff
end

/-! ## Sample -/
noncomputable section
namespace NBody.Coeff
open Matrix
variable {i j a : Idx}

def place (j a : Idx) (q z : Fin 2 → ℝ) : Space 3 2 :=
  fun i => if i = j then q else if i = a then z else 0

def sample (j a : Idx) : St := (place j a ![3,0] ![0,4], place j a ![1,2] ![1,-1])
def extra (j a : Idx) (v : Fin 4 → ℝ) : St :=
  (place j a 0 ![v 0,v 1],place j a 0 ![v 2,v 3])
def probe (j a : Idx) (u : Fin 3 → ℝ) : St :=
  (place j a ![u 0,0] 0,place j a ![u 1,u 2] 0)

theorem sample_free (h : Labels i j a) : Free (sample j a) := by
  have cases3 (b : Idx) : b = i ∨ b = j ∨ b = a := by
    have hu : ({i,j,a} : Finset Idx) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h.ij,h.ia,h.ja])
    have hm : b ∈ ({i,j,a} : Finset Idx) := hu.symm ▸ Finset.mem_univ b
    simpa using hm
  intro b c hbc
  rcases cases3 b with rfl|rfl|rfl <;> rcases cases3 c with rfl|rfl|rfl <;>
    norm_num [dist2,sample,place,Fin.sum_univ_succ,h.ij,h.ia,h.ja,h.ja.symm] at *

def sA : Data := ⟨-12,9,-9,5,0,-6,1/5⟩
def sB : Data := ⟨-4,2,0,8,3,-1,1/4⟩
def tA (v : Fin 4 → ℝ) : Data :=
  ⟨-3*v 1 - 3*v 2 + 4*v 3, -6*v 3, 3*v 0,v 0+2*v 1,3*v 2,v 2+2*v 3,
    (3*v 0 - 4*v 1)/125⟩
def tB (v : Fin 4 → ℝ) : Data :=
  ⟨v 0 - v 1 + 4*v 3, 2*v 2-2*v 3,3*v 0,v 0+2*v 1,3*v 2,v 2+2*v 3,-v 1/16⟩

theorem at_sample (h : Labels i j a) (v : Fin 4 → ℝ) :
    let x := sample j a
    let z := extra j a v
    geom i j j a x = sA ∧ geom i j i a x = sB ∧
    tangent i j j a x z = tA v ∧ tangent i j i a x z = tB v ∧
    tangent i j j i x z = ⟨0,0,0,0,0,0,0⟩ ∧ tangent i j i j x z = ⟨0,0,0,0,0,0,0⟩ := by
  have h25 : Real.sqrt 25 = 5 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h16 : Real.sqrt 16 = 4 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [geom,G,ip,dist2,rel,sample,extra,place,dg,tangent,sA,sB,tA,tB,Fin.sum_univ_succ,
    h.ij,h.ia,h.ja,h.ja.symm,h25,h16,Data.mk.injEq]
  all_goals ring_nf
  all_goals simp

theorem vanish (s : Data) (k : ℕ) (hk : k < 4) :
    DY (k+2) s ⟨0,0,0,0,0,0,0⟩ = 0 := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [DY,dy2,dy3,dy4,dy5]

set_option maxHeartbeats 3000000 in
theorem b2_identity (v : Fin 4 → ℝ) (k : Fin 4) :
    DY (k.val+2) sA (tA v) - DY (k.val+2) sB (tB v) =
      (k.val.factorial : ℝ) * (B2 *ᵥ v) k := by
  fin_cases k <;> norm_num [DY,dy2,dy3,dy4,dy5,sA,sB,tA,tB,B2,mulVec,dotProduct,
    Fin.sum_univ_succ,Nat.factorial] <;> ring
end NBody.Coeff
end

/-! ## Planar -/
noncomputable section
namespace NBody
namespace Coeff
open Matrix
variable {i j a : Idx}

def mat (m : Mass) (i j a : Idx) := fderiv ℝ (jetsN m i j 7 0) (sample j a)
def lo (k : Fin 3) : Fin 7 := ⟨k.val, by omega⟩
def hi (k : Fin 4) : Fin 7 := ⟨k.val+3, by omega⟩

theorem lower_rows (h : Labels i j a) (m : Mass) (v : Fin 4 → ℝ) (k : Fin 4) :
    mat m i j a (extra j a v) (hi k) =
    (m a * (k.val.factorial : ℝ)) * (B2 *ᵥ v) k := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := at_sample h v
  unfold mat
  rw [rowN m i j 0 (sample_free h)]
  simp only [hi, normalized_rate m h k.val k.isLt (sample_free h), mix,
    ha,hb,hc,hd,he,hf,vanish _ k.val k.isLt]
  rw [mul_assoc (m a), ← b2_identity v k]
  ring

theorem top (h : Labels i j a) (m : Mass) (z : St) :
    let x := sample j a
    mat m i j a z 0 = dg false i j false i j x z ∧
    mat m i j a z 1 = 2 * dg true i j false i j x z ∧
    mat m i j a z 2 = 2 * dg true i j true i j x z := by
  have he : normJet (d:=2) m i j 2 0 = (fun x => 2 * G true i j true i j x) := by
    funext x; simp [normJet]
  have h0 : normJet (d:=2) m i j 0 0 = G false i j false i j := dist_as_G _ _
  have g (t) := (G_rule true i j t i j (sample j a)).1.hasFDerivAt.const_mul 2
  simp only [mat,rowN m i j 0 (sample_free h)]
  refine ⟨?_,?_,?_⟩
  · rw [show (0:Fin 7).val = 0 by rfl,h0]
    exact (G_rule ..).2 z
  · rw [show fderiv ℝ (normJet m i j (1:Fin 7).val 0) (sample j a) = _ from (g false).fderiv,
      _root_.smul_apply,smul_eq_mul,(G_rule ..).2]; rfl
  · rw [show (2:Fin 7).val = 2 by rfl,he,(g true).fderiv,_root_.smul_apply,
      smul_eq_mul,(G_rule ..).2]; rfl

theorem top_extra (h : Labels i j a) (m : Mass) (v : Fin 4 → ℝ) (k : Fin 3) :
    mat m i j a (extra j a v) (lo k) = 0 := by
  obtain ⟨h0,h1,h2⟩ := top h m (extra j a v)
  fin_cases k <;> norm_num [lo,h0,h1,h2] <;> norm_num [dg,rel,extra,place,h.ij,h.ia,h.ja,ip]

theorem top_probe (h : Labels i j a) (m : Mass) (u : Fin 3 → ℝ) (k : Fin 3) :
    mat m i j a (probe j a u) (lo k) = (baseMinor *ᵥ u) k := by
  obtain ⟨h0,h1,h2⟩ := top h m (probe j a u)
  fin_cases k <;> norm_num [lo,h0,h1,h2] <;> norm_num [dg,rel,probe,sample,place,h.ij,h.ia,h.ja,
    ip,Fin.sum_univ_succ,baseMinor,mulVec,dotProduct] <;> ring

theorem sample_onto (h : Labels i j a) (m : Mass) (hm : m a ≠ 0) :
    Function.Surjective (mat m i j a) := by
  intro b
  let c : Fin 3 → ℝ := b ∘ lo
  let u := baseMinor⁻¹ *ᵥ c
  let x := probe j a u
  let y (k : Fin 4) := (b (hi k) - mat m i j a x (hi k)) / (m a * (k.val.factorial : ℝ))
  let v := C2 *ᵥ y
  have hbase : baseMinor *ᵥ u = c := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [base_det];norm_num)),one_mulVec]
  have hextra : B2 *ᵥ v = y := by unfold v; rw [mulVec_mulVec,cert2,one_mulVec]
  refine ⟨x + extra j a v,?_⟩
  ext k
  rw [map_add,Pi.add_apply]
  by_cases hk : k.val < 3
  · let t : Fin 3 := ⟨k.val,hk⟩
    rw [show k = lo t by rfl, top_extra h,add_zero, top_probe h,hbase]
    rfl
  · let t : Fin 4 := ⟨k.val-3,by omega⟩
    have ht : k = hi t := Fin.ext (by simp [t,hi];omega)
    rw [ht,lower_rows h,hextra]
    unfold y
    rw [mul_div_cancel₀ _ (mul_ne_zero hm (by exact_mod_cast t.val.factorial_ne_zero))]
    ring

end Coeff
open Coeff

theorem planar_full (m : Fin 3 → ℝ) (hm : ∀ a, 0 < m a)
    (i j : Fin 3) (hij : i ≠ j) : Full 2 m i j 7 := by
  have he : ∃ a : Fin 3, Labels i j a := by
    have hc : ({i,j} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      simp [hij]
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    simp at ha
    exact ⟨a,hij,Ne.symm ha.1,Ne.symm ha.2⟩
  obtain ⟨a,ha⟩ := he
  exact rank_zero m i j 7 (sample_free ha) (sample_onto ha m (hm a).ne')

theorem planar_minimum (m : Fin 3 → ℝ) (hm : ∀ a, 0 < m a)
    (i j : Fin 3) (hij : i ≠ j) : IsLeast {k | Law 2 m i j k} 7 := by
  refine ⟨(three_bounds m i j).1,?_⟩
  intro k hk
  exact le_of_not_gt fun h => no_shorter (planar_full m hm i j hij) h hk
end NBody
end
