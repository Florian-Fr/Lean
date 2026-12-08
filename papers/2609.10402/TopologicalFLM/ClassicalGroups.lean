module

public import TopologicalFLM.GeometricPowers
public import TopologicalFLM.CupPowers
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open MonoidalCategory
abbrev SO (n : ℕ) := ↥(Matrix.specialOrthogonalGroup (Fin n) ℝ)
abbrev Unitary (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)
abbrev SU (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)
abbrev maxPow (n : ℕ) := 2^Nat.clog 2 n
/-- The degree-one part of the classical truncated polynomial
presentation of H*(SO(n);F₂), v2 [26]. -/
def OrthogonalInput := ∀ n,2 ≤ n → ∃ x : Height.H (SO n) 1,∀ l,l+1 < maxPow n → Height.power x l ≠ 0

theorem height_map (a : Height.H Y 1) (f : C(X,Y)) (l) :
    pull f Height.R _ (Height.power a l) = Height.power (pull f Height.R _ a) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Height.power,Height.power,←ih]
    exact (TopCat.singularCup_naturality (TopCat.ofHom f) Height.F (λ_ Height.R).inv (λ_ Height.R).hom
      1 (l+1) (l+1+1) _ a (Height.power a l)).symm

/-- Corollary 28 with both explicit inequalities. -/
theorem special_orthogonal (h : OrthogonalInput) (n) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SO n)) :
    Real.exp (Real.sqrt (maxPow n-1:ℕ)/2)/2 ≤ (Fintype.card V:ℝ) ∧
    Real.exp (Real.sqrt (n-1:ℕ)/2)/2 ≤ Real.exp (Real.sqrt (maxPow n-1:ℕ)/2)/2 := by
  have hs : n ≤ maxPow n := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  obtain ⟨a,ha⟩ := h n hn
  let l := maxPow n - 2
  have hl : l+1=maxPow n-1 := by unfold l;omega
  have hh : Height.power (pull e.toFun Height.R 1 a) l ≠ 0 := by
    rw [←height_map]
    intro h'
    have hg := pull_comp e.invFun e.toFun Height.R (l+1) (Height.power a l)
    rw [h',map_zero,pull_homotopic e.right_inv] at hg
    exact ha l (by omega) (by simpa [pull] using hg)
  have hb := (Height.cup_power_bound K _ _ hh).2
  rw [hl,Nat.card_eq_fintype_card] at hb
  exact ⟨hb,by gcongr⟩

abbrev degree (j : ℕ) := 2*j-1
abbrev Odd (X : Type) [TopologicalSpace X] (j : ℕ) := Class X (ZMod 2) (degree j)

/-- The part of the classical cohomology presentation and Wu formula
used in (30)–(31). The operation from j to k represents Sq^{2(k-j)}. -/
structure Wu (X : Type) [TopologicalSpace X] (n : ℕ) where
  x (j : ℕ) : Odd X j
  nonzero (j) : 2 ≤ j → j ≤ n → x j ≠ 0
  op (j k : ℕ) (Y : Type) [TopologicalSpace Y] : Odd Y j → Odd Y k
  natural (j k) (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (f : C(A,B)) (z : Odd B j) :
    pull f _ _ (op j k B z) = op j k A (pull f _ _ z)
  formula (j k : ℕ) : 2 ≤ j → j ≤ k → k ≤ n → k-j ≤ j-1 →
    op j k X (x j) = if (j-1).choose (k-j) % 2 = 1 then x k else 0

def UnitaryInput := ∀ n,Nonempty (Wu (Unitary n) n)
def SpecialUnitaryInput := ∀ n,Nonempty (Wu (SU n) n)
def seq (m : ℕ) := 2^m+1
theorem seq_step (m : ℕ) : seq (m+1) = 2*seq m-1 := by unfold seq; rw [pow_succ];omega
theorem seq_ge (m : ℕ) : 2 ≤ seq m := by have : 0 < 2^m := pow_pos (by decide) _;unfold seq;omega

theorem Wu.square {n} (t : Wu X n) (m : ℕ) (hm : seq (m+1) ≤ n) :
    t.op (seq m) (seq (m+1)) X (t.x (seq m)) = t.x (seq (m+1)) := by
  have h := seq_ge m
  have hs := seq_step m
  rw [t.formula _ _ h (by omega) hm (by omega),show seq (m+1)-seq m=seq m-1 by omega]
  simp

def Wu.iterate {n} (t : Wu X n) (Y : Type) [TopologicalSpace Y] (z : Odd Y (seq 0)) :
    (m : ℕ) → Odd Y (seq m)
  | 0 => z
  | m+1 => t.op (seq m) (seq (m+1)) Y (t.iterate Y z m)

theorem Wu.iterate_eq {n} (t : Wu X n) (m) (hm : seq m ≤ n) :
    t.iterate X (t.x (seq 0)) m = t.x (seq m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := seq_step m
    have := seq_ge m
    rw [iterate,ih (by omega),square _ _ hm]

theorem Wu.iterate_map {n} (t : Wu X n) {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (z : Odd B (seq 0)) (m) :
    pull f _ _ (t.iterate B z m) = t.iterate A (pull f _ _ z) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate,natural,ih,iterate]

theorem seq_log_le {n : ℕ} (hn : 2 ≤ n) : seq (Nat.log 2 (n-1)) ≤ n := by
  have h : 2 ^ Nat.log 2 (n-1) ≤ n-1 := Nat.pow_log_le_self _ (by omega)
  unfold seq
  omega

/-- A nonzero iterate on any space detects the vertex bound for that space. -/
theorem Wu.detect_iterate {n} (t : Wu X n) (a : Odd Y (seq 0)) (hn : 2 ≤ n)
    (high : t.iterate Y a (Nat.log 2 (n-1)) ≠ 0) (e : HomotopyEquiv K.Realization Y) :
    Estimates 3 (degree (seq (Nat.log 2 (n-1)))) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V) := by
  let m := Nat.log 2 (n-1)
  have hd : n ≤ degree (seq m) := by
    have h : n-1 < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h
    unfold degree seq;omega
  have he := pull_ne e high
  have hN := nodes K (by omega : 0 < degree (seq m)) he
  obtain ⟨Z,j,_,_,hj⟩ := cohomology_surj K (r := 3) hN
  let M := co (ZMod 2)
  obtain ⟨z,hz⟩ := hj ℤ _ M (degree (seq 0)) (by decide) (pull e.toFun _ _ a)
  have hb : degree (seq m) ≤ dimension 3 (Fintype.card V) := by
    by_contra! h
    have := vanishes Z M h
    have hzero : t.iterate Z.set z m = 0 := Subsingleton.elim _ _
    apply he
    rw [t.iterate_map,←hz,←t.iterate_map,hzero,map_zero]
  exact ⟨estimates hN hb,estimates hN (hd.trans hb)⟩

theorem wu_detection {n} (t : Wu X n) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization X) :
    Estimates 3 (degree (seq (Nat.log 2 (n-1)))) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V) := by
  apply Wu.detect_iterate K t (t.x (seq 0)) hn _ e
  rw [t.iterate_eq _ (seq_log_le hn)]
  exact t.nonzero _ (seq_ge _) (seq_log_le hn)

theorem unitary (h : UnitaryInput) (n) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (Unitary n)) :
    Estimates 3 n (Fintype.card V) := (wu_detection K (h n).some hn e).2
theorem special_unitary (h : SpecialUnitaryInput) (n) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SU n)) :
    Estimates 3 n (Fintype.card V) := (wu_detection K (h n).some hn e).2
end TopologicalFLM.Geometry
