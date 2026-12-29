module

public import TopComb.AlgebraicHelly.Basic
import Mathlib.Data.Fintype.Pi

/-! # Generic colorful Helly, arXiv:1508.02380, Section 5 -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}
variable {P : Set E → Prop}

/-- Monotonicity on convex sets. -/
def Increasing (P : Set E → Prop) :=
  ∀ ⦃A B⦄, Convex ℝ A → Convex ℝ B → A ⊆ B → P A → P B

/-- A minimal convex set having the property. -/
def MinimalTrue (P : Set E → Prop) (A : Set E) :=
  Convex ℝ A ∧ P A ∧ ∀ B ⊆ A, Convex ℝ B → P B → B = A

/-- Definition 5.2(3), in terms of nested convex cuts. Parallel halfspaces
are an instance. The cut needed for each set is least by inclusion. -/
def Orderable (P : Set E → Prop) :=
  ∀ T : Finset (Set E), (∀ K ∈ T, Convex ℝ K ∧ P K) →
    ∃ (H : ℝ → Set E) (τ : Set E → ℝ), Monotone H ∧ (∀ a, Convex ℝ (H a)) ∧
      ∀ K ∈ T, P (K ∩ H (τ K)) ∧ (∀ a, P (K ∩ H a) → H (τ K) ⊆ H a) ∧
        ∃! B, B ⊆ K ∩ H (τ K) ∧ MinimalTrue P B

/-- Definition 5.2(4). All color classes are nonempty. -/
def Colorable (P : Set E → Prop) (n : ℕ) :=
  ∀ {J : Type} [Fintype J], Fintype.card J = n → ∀ F : J → Finset (Set E),
    (∀ i, (F i).Nonempty) → (∀ i, ∀ K ∈ F i, Convex ℝ K) →
    (∀ g : J → Set E, (∀ i, g i ∈ F i) → P (cut g univ)) →
      ∃ i, P (⋂ K ∈ F i, K)

variable [Fintype I]

/-- The extra cut is a single additional constraint. -/
theorem extra (hi : Increasing P) (hb : Bound P (Fintype.card I))
    {U : I → Set E} (hc : ∀ i, Convex ℝ (U i)) {H : Set E} (hh : Convex ℝ H)
    (hu : P (cut U univ)) (hd : ∀ i, P (cut U (univ.erase i) ∩ H)) :
    P (cut U univ ∩ H) := by
  let V : Option I → Set E := fun i => i.elim H U
  have hv (i) (_ : i ∈ univ) : Convex ℝ (V i) := by cases i; exact hh; exact hc _
  have he : cut V univ = cut U univ ∩ H := by
    ext x
    simp [cut,V,Option.forall,and_comm]
  rw [← he]
  apply hb V univ hv
  intro t _ ht
  obtain ⟨i,_,hi'⟩ := exists_mem_notMem_of_card_lt_card
    (show #t < #univ by simpa using Nat.lt_succ_of_le ht)
  have hcv := convex_cut (s := t) (U := V) fun j _ => hv j (mem_univ _)
  have hcu := fun s => convex_cut (s := s) (U := U) (fun i _ => hc i)
  cases i with
  | none =>
    refine hi (hcu univ) hcv ?_ hu
    rintro x hx (_|j) hj
    · contradiction
    exact hx j (mem_univ _)
  | some i =>
    refine hi ((hcu (univ.erase i)).inter hh) hcv ?_ (hd i)
    rintro x hx (_|j) hj
    · exact hx.2
    exact hx.1 j (mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩)

/-- Theorem 5.3 of arXiv:1508.02380. Any positive Helly bound may be used. -/
theorem colorful (hi : Increasing P) (ho : Orderable P) (hn : 0 < h)
    (hb : Bound P h) : Colorable P h := by
  intro J fj hj F hf hc hr
  subst h
  have : Nonempty J := Fintype.card_pos_iff.mp hn
  let X := ∀ i, ↥(F i)
  have : Nonempty X := ⟨fun i => ⟨(hf i).choose,(hf i).choose_spec⟩⟩
  let U (x : X) (i) := (x i).val
  let K (x : X) (s : Finset J) := cut (U x) s
  have hcu (x : X) (i) : Convex ℝ (U x i) := hc i _ (x i).property
  have hck (x : X) (s : Finset J) : Convex ℝ (K x s) :=
    convex_cut fun i _ => hcu x i
  have hpk (x : X) (s : Finset J) : P (K x s) :=
    hi (hck x univ) (hck x s) (cut_anti (subset_univ _)) (hr _ fun i => (x i).property)
  let T := (univ : Finset (X × Finset J)).image fun p => K p.1 p.2
  have ht (x : X) (s : Finset J) : K x s ∈ T := mem_image.mpr ⟨(x,s),mem_univ _,rfl⟩
  have he (B) (hB : B ∈ T) : Convex ℝ B ∧ P B := by
    obtain ⟨⟨x,s⟩,_,rfl⟩ := mem_image.mp hB
    exact ⟨hck x s,hpk x s⟩
  obtain ⟨H,τ,hm,hH,hτ⟩ := ho T he
  let f (p : X × J) := τ (K p.1 (univ.erase p.2))
  obtain ⟨⟨x,j⟩,_,hmax⟩ := exists_max_image univ f univ_nonempty
  let A := K x (univ.erase j)
  obtain ⟨B,⟨hb₁,hb₂⟩,huniq⟩ := (hτ A (ht x _)).2.2
  refine ⟨j,hi hb₂.1 (convex_iInter₂ (fun D hD => hc j D hD)) ?_ hb₂.2.1⟩
  apply Set.subset_iInter₂
  intro D hD
  let y : X := Function.update x j ⟨D,hD⟩
  have ey : U y j = D := by simp [U,y]
  have hy : K y univ ⊆ A := by
    intro a ha i hi
    simpa [U,y,(mem_erase.mp hi).1] using ha i (mem_univ i)
  have hp : P (K y univ ∩ H (τ A)) := by
    refine extra hi hb (hcu y) (hH _) (hpk y univ) ?_
    intro i
    exact hi ((hck y _).inter (hH _)) ((hck y _).inter (hH _))
      (Set.inter_subset_inter (Set.Subset.refl _) (hm (hmax (y,i) (mem_univ _))))
      (hτ _ (ht y (univ.erase i))).1
  obtain ⟨_,hm',⟨C,⟨hc₁,hc₂⟩,_⟩⟩ := hτ _ (ht y univ)
  have heq : C = B := huniq C ⟨hc₁.trans (Set.inter_subset_inter hy (hm' _ hp)),hc₂⟩
  rw [← heq,← ey]
  exact fun a ha => (hc₁ ha).1 j (mem_univ _)

end TopComb.AlgebraicHelly
