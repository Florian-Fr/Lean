module

public import TopologicalFLM.Refined
public import TopologicalFLM.Sphere
public import TopologicalFLM.VCBound

@[expose] public section
noncomputable section
namespace TopologicalFLM.Sign
open TopComb

open Signed Examples
open scoped Classical
variable {I J : Type} [Fintype J] (A : I → J → ℝ)
def both : Label I → J → ℝ := fun a j => val (fun i => A i j) a

omit [Fintype J] in
theorem both_total (h : Total A) : Total (both A) := by
  intro i j
  rcases i with i|i
  · exact h _ _
  rcases h i j with hp|hp <;> simp [both,val,hp]

theorem missing (s : Finset J) (hs : vc A < s.card) :
    ∃ a : J → Bool,∀ i,¬∀ j ∈ s,A i j = if a j then 1 else -1 := by
  have h : ¬Shattered A s := fun h => hs.not_ge (dim_le h)
  simp only [Shattered,not_forall,not_exists] at h ⊢
  exact h

/-- Two disjoint blocks of d+1 coordinates each have a missing pattern.
Reverse the missing pattern on the second block to exclude negative rows. -/
theorem vc_both : vc (both A) ≤ 2*vc A+1 := by
  refine Finset.sup_le fun s hs => ?_
  have sh := (Finset.mem_filter.mp hs).2
  by_contra! h
  obtain ⟨t,ht,he⟩ := Finset.exists_subset_card_eq (show vc A+1 ≤ s.card by omega)
  obtain ⟨a,ha⟩ := missing A t (by omega)
  obtain ⟨b,hb⟩ := missing A (s \ t) (by rw [Finset.card_sdiff_of_subset ht];omega)
  obtain ⟨i,hi⟩ := sh (fun j => if j ∈ t then a j else !(b j))
  rcases i with i|i
  · apply ha i
    intro j hj
    simpa [both,val,hj] using hi j (ht hj)
  apply hb i
  intro j hj
  obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
  have he := hi j hj
  cases h' : b j <;> simp [both,val,hj',h'] at he ⊢ <;> linarith

/-- Spherical dimension at least d. The values must lie in positive row
simplices. By oddness the reflected values do as well, giving precisely
the intersection of the original complex and its antipode. -/
def SphericalGE (d : ℕ) := ∃ f : C(Sphere d,points A),
    (∀ x,f (-x) = neg A (f x)) ∧ ∀ x,positive A (f x).val

theorem spherical_le {d} (h : SphericalGE A d) : CoindexGE (neg A) d := by
  obtain ⟨f,h,_⟩ := h;exact ⟨f,h⟩

theorem points_iff (p : Label J → ℝ) : p ∈ points A ↔ p ∈ simplex (Label J) ∧ positive (both A) p := Iff.rfl

theorem spherical_both (d : ℕ) : SphericalGE (both A) d ↔ CoindexGE (neg A) d := by
  constructor
  · rintro ⟨f,hf,hs⟩
    have h x := (points_iff A _).mpr ⟨(f x).2.1,hs x⟩
    exact ⟨⟨fun x => ⟨(f x).val,h x⟩,(continuous_subtype_val.comp f.continuous).subtype_mk _⟩,
      fun x => by have he := congrArg Subtype.val (hf x); exact Subtype.ext he⟩
  rintro ⟨f,hf⟩
  have h (x) : (f x).val ∈ points (both A) := by
    obtain ⟨hp,a,ha⟩ := (points_iff A _).mp (f x).2
    exact ⟨hp,.inl a,ha⟩
  exact ⟨⟨fun x => ⟨(f x).val,h x⟩,(continuous_subtype_val.comp f.continuous).subtype_mk _⟩,
    fun x => by have he := congrArg Subtype.val (hf x); exact Subtype.ext he,fun x => (points_iff A _).mp (f x).2 |>.2⟩

def VCControls (P : ∀ (I J : Type) [Fintype J],(I → J → ℝ) → ℕ → Prop) :=
  ∀ k : ℕ,∃ B : ℕ,∀ (I J : Type) [Fintype I] [Fintype J] (A : I → J → ℝ),Total A → vc A ≤ k →
    ∀ d,P I J A d → d ≤ B

theorem equivalent_questions : VCControls (fun _ _ _ A => SphericalGE A) ↔
    VCControls (fun _ _ _ A => CoindexGE (neg A)) := by
  constructor
  · intro h k
    obtain ⟨b,hb⟩ := h (2*k+1)
    exact ⟨b,fun I J _ _ A ht hk d hd => hb (Label I) J (both A) (both_total A ht)
      ((vc_both A).trans (by omega)) d ((spherical_both A d).mpr hd)⟩
  intro h k
  obtain ⟨b,hb⟩ := h k
  exact ⟨b,fun I J _ _ A ht hk d hd => hb I J A ht hk d (spherical_le A hd)⟩

/-- Section 5.3: since the coindex is at most the index, the partial-matrix
VC bound also bounds the coindex. -/
theorem coindex_vc_bound [Nonempty J] {d : ℕ} (h : CoindexGE (neg A) d) :
    (d : ℝ) ≤ 1040 * (vc A : ℝ) * Real.log (2*(Fintype.card J : ℝ))^2 :=
  WithTop.coe_le_coe.mp (h.le_index.trans (vc_bound A))

/-- Section 5.3: for total matrices of fixed VC dimension, equation (39)
also bounds the coindex. -/
theorem coindex_fixed_vc [Nonempty I] [Nonempty J] (ht : Total A) (hd : 0 < vc A)
    (hn : 2 ≤ Fintype.card J) {d : ℕ} (h : CoindexGE (neg A) d) :
    (d : ℝ) ≤ (2*6^(vc A)+32*(vc A : ℝ)) *
      Real.log (2*(Fintype.card J : ℝ)) ^ (2*(vc A : ℝ)/((vc A : ℝ)+1)) :=
  WithTop.coe_le_coe.mp (h.le_index.trans (fixed_vc A ht hd hn))

end TopologicalFLM.Sign
