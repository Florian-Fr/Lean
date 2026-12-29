module

public import TopComb.Expansion.Multipartite

@[expose] public section

/-! # Signed finite cochains over a field

Cochain degree is indexed by the number of vertices, including the augmented empty
face. The support norm is the ordinary face norm applied to the binary support
indicator, independent of the coefficient field.
-/

noncomputable section

open Finset TopComb.Expansion
open scoped Classical

namespace TopComb.TopologicalPach

variable {α K : Type*} [Field K]

section Differential

variable [LinearOrder α]

/-- The signed simplicial coboundary, in the increasing vertex orientation. -/
def signedCobd (K : Type*) [Field K] : (Finset α → K) →ₗ[K] (Finset α → K) where
  toFun φ s := ∑ v ∈ s, SetChain.sgn K s v * φ (s.erase v)
  map_add' φ ψ := by ext s; simp [mul_add, sum_add_distrib]
  map_smul' a φ := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro v _
    ring

theorem signedCobd_apply (φ : Finset α → K) (s : Finset α) :
    signedCobd K φ s = ∑ v ∈ s, SetChain.sgn K s v * φ (s.erase v) := rfl

/-- Evaluation of a cochain on a finite chain. -/
def signedEval (φ : Finset α → K) : (Finset α →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K φ

omit [LinearOrder α] in
@[simp] theorem signedEval_single (φ : Finset α → K) (s : Finset α) (a : K) :
    signedEval φ (Finsupp.single s a) = a * φ s := by simp [signedEval]

theorem signedEval_bdFace (φ : Finset α → K) (s : Finset α) :
    signedEval φ (SetChain.bdFace K s) = signedCobd K φ s := by
  simp [SetChain.bdFace,signedCobd_apply]

theorem signedEval_bd (φ : Finset α → K) (c : Finset α →₀ K) :
    signedEval φ (SetChain.bd K c) = signedEval (signedCobd K φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s a => rw [SetChain.bd_single,map_smul,signedEval_bdFace,signedEval_single,smul_eq_mul]

theorem signedCobd_sq (φ : Finset α → K) :
    signedCobd K (signedCobd K φ) = 0 := by
  ext s
  rw [← signedEval_bdFace, ← signedEval_bd, SetChain.bd_bdFace, map_zero, Pi.zero_apply]

/-- Cocycle on faces with k vertices. -/
def IsSignedCocycle (S : Set (Finset α)) (k : ℕ) (φ : Finset α → K) : Prop :=
  ∀ t ∈ S, t.card = k+1 → signedCobd K φ t = 0

/-- Coboundary on faces with k vertices. -/
def IsSignedCoboundary (S : Set (Finset α)) (k : ℕ) (φ : Finset α → K) : Prop :=
  ∃ ψ, ∀ t ∈ S, t.card = k → φ t = signedCobd K ψ t

/-- Every `k`-cocycle on the faces in `S` with coefficients in `K` is a coboundary. -/
def SignedCohomologyVanishes (K : Type*) [Field K] (S : Set (Finset α)) (k : ℕ) : Prop :=
  ∀ φ : Finset α → K, IsSignedCocycle S k φ → IsSignedCoboundary S k φ

theorem isSignedCoboundary_signedCobd (S : Set (Finset α)) (k : ℕ) (φ : Finset α → K) :
    IsSignedCoboundary S k (signedCobd K φ) := ⟨φ, fun _ _ _ => rfl⟩

theorem isSignedCocycle_signedCobd (S : Set (Finset α)) (k : ℕ) (φ : Finset α → K) :
    IsSignedCocycle S k (signedCobd K φ) := fun t _ _ => by rw [signedCobd_sq]; rfl

theorem signedCobd_congr {S : Set (Finset α)} {k : ℕ} {φ ψ : Finset α → K}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h : ∀ s ∈ S, s.card = k → φ s = ψ s)
    {t : Finset α} (ht : t ∈ S) (hc : t.card = k+1) :
    signedCobd K φ t = signedCobd K ψ t := by
  rw [signedCobd_apply,signedCobd_apply]
  refine sum_congr rfl fun v hv => ?_
  rw [h _ (hS t ht _ (erase_subset _ _)) (by rw [card_erase_of_mem hv,hc,Nat.add_sub_cancel])]

theorem IsSignedCoboundary.isCocycle {S : Set (Finset α)} {k : ℕ} {φ : Finset α → K}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h : IsSignedCoboundary S k φ) :
    IsSignedCocycle S k φ := by
  obtain ⟨ψ,hψ⟩ := h
  exact fun t ht hc => (signedCobd_congr hS hψ ht hc).trans
    (isSignedCocycle_signedCobd S k ψ t ht hc)

end Differential

section Norm

variable [Fintype α]

/-- The mod-two indicator of the support, excluding any zero coefficients. -/
def signedSupportIndicator (φ : Finset α → K) : Finset α → ZMod 2 :=
  fun s => if φ s = 0 then 0 else 1

omit [Fintype α] in
@[simp] theorem signedSupportIndicator_ne_zero (φ : Finset α → K) (s : Finset α) :
    signedSupportIndicator φ s ≠ 0 ↔ φ s ≠ 0 := by
  by_cases h : φ s = 0 <;> simp [signedSupportIndicator,h]

/-- Apply a face norm to the support of an arbitrary-field cochain. -/
def signedNorm (N : FaceNorm α) (S : Set (Finset α)) (k : ℕ) (φ : Finset α → K) : ℝ :=
  N.norm S k (signedSupportIndicator φ)

theorem signedNorm_eq (N : FaceNorm α) (S : Set (Finset α)) (k : ℕ) (φ : Finset α → K) :
    signedNorm N S k φ = N ((SetChain.facesFin S k).filter fun s => φ s ≠ 0) := by
  simp [signedNorm,FaceNorm.norm]

variable (N : FaceNorm α) {S : Set (Finset α)} {k : ℕ}

theorem signedNorm_nonneg (φ : Finset α → K) : 0 ≤ signedNorm N S k φ := N.norm_nonneg _

theorem signedNorm_mono {φ ψ : Finset α → K} (h : ∀ s ∈ S, s.card = k → φ s ≠ 0 → ψ s ≠ 0) :
    signedNorm N S k φ ≤ signedNorm N S k ψ := by
  apply N.norm_mono
  simpa only [signedSupportIndicator_ne_zero] using h

theorem signedNorm_same_support {φ ψ : Finset α → K}
    (h : ∀ s ∈ S, s.card = k → (φ s ≠ 0 ↔ ψ s ≠ 0)) :
    signedNorm N S k φ = signedNorm N S k ψ :=
  le_antisymm (signedNorm_mono N fun s hs hk => (h s hs hk).mp)
    (signedNorm_mono N fun s hs hk => (h s hs hk).mpr)

theorem signedNorm_congr {φ ψ : Finset α → K}
    (h : ∀ s ∈ S, s.card = k → φ s = ψ s) :
    signedNorm N S k φ = signedNorm N S k ψ :=
  signedNorm_same_support N fun s hs hk => by rw [h s hs hk]

@[simp] theorem signedNorm_zero : signedNorm N S k (0 : Finset α → K) = 0 := by
  rw [signedNorm_eq]
  simp

theorem signedNorm_eq_zero {φ : Finset α → K} (h : ∀ s ∈ S, s.card = k → φ s = 0) :
    signedNorm N S k φ = 0 := by rw [signedNorm_congr N (ψ := 0) h,signedNorm_zero]

theorem signedNorm_add_le (φ ψ : Finset α → K) :
    signedNorm N S k (φ+ψ) ≤ signedNorm N S k φ + signedNorm N S k ψ := by
  rw [signedNorm_eq,signedNorm_eq,signedNorm_eq]
  refine N.le_add' _ _ _ fun s hs => ?_
  obtain ⟨h1,h2⟩ := mem_filter.1 hs
  by_cases hφ : φ s = 0
  · right
    exact mem_filter.2 ⟨h1, by simpa [hφ] using h2⟩
  · left
    exact mem_filter.2 ⟨h1,hφ⟩

theorem signedNorm_sum_le {ι : Type*} (I : Finset ι) (φ : ι → Finset α → K) :
    signedNorm N S k (∑ i ∈ I, φ i) ≤ ∑ i ∈ I, signedNorm N S k (φ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (signedNorm_add_le N _ _).trans (by gcongr)

theorem signedNorm_smul {a : K} (ha : a ≠ 0) (φ : Finset α → K) :
    signedNorm N S k (a • φ) = signedNorm N S k φ :=
  signedNorm_same_support N fun s _ _ => by simp [smul_eq_mul,ha]

@[simp] theorem signedNorm_neg (φ : Finset α → K) :
    signedNorm N S k (-φ) = signedNorm N S k φ :=
  signedNorm_same_support N fun s _ _ => by simp

theorem signedNorm_const_nonzero {a : K} (ha : a ≠ 0) :
    signedNorm N S k (fun _ => a) = N.norm S k 1 := by
  unfold signedNorm
  apply N.norm_congr
  intro s _ _
  simp [signedSupportIndicator,ha]

theorem signedNorm_normalized (S : Set (Finset α)) (k : ℕ) (φ : Finset α → K) :
    signedNorm (normalizedNorm S) S k φ =
      #((SetChain.facesFin S k).filter fun s => φ s ≠ 0) / (#(SetChain.facesFin S k) : ℝ) := by
  rw [signedNorm,normalizedNorm_norm]
  simp

end Norm

/-- The usual cofilling inequality with coefficients in K; k is the number of
vertices in the primitive faces. -/
def SignedCofilling (K : Type*) [Field K] [Fintype α] [LinearOrder α]
    (N : FaceNorm α) (S : Set (Finset α)) (k : ℕ) (L : ℝ) : Prop :=
  ∀ φ : Finset α → K, ∃ ψ, (∀ t ∈ S, t.card = k+1 → signedCobd K ψ t = signedCobd K φ t) ∧
    signedNorm N S k ψ ≤ L * signedNorm N S (k+1) (signedCobd K φ)

end TopComb.TopologicalPach
