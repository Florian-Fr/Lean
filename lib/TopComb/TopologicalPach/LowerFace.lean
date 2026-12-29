module

public import TopComb.TopologicalPach.CochainHit
public import TopComb.TopologicalPach.Blowup
public import TopComb.TopologicalPach.ManifoldMultipartite
public import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! # Dense lower-dimensional hitting families

An overlap point lying in the images of many lower-dimensional colorful
simplices already gives a Pach family. Choose one color type of those
simplices by pigeonholing, apply the blow-up theorem to its dense relation,
and extend the resulting box freely in the omitted colors. This permits
the overlap argument to reduce to the case where every point meets few
lower-dimensional simplices, without a general-position assumption.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset TopComb Expansion SetChain
open scoped Classical

variable {d n r t : ℕ} {M : Type*}

/-- A colorful simplex using only the colors specified by an embedding. -/
def partialTransversal (e : Fin r ↪ Fin (d+1)) (a : Fin r → Fin n) : Finset (Vert d n) :=
  univ.image fun i => (e i,a i)

/-- Transversals of the prescribed colors whose closed faces map over a point. -/
def lowerTypeHit (e : Fin r ↪ Fin (d+1)) (f : (complex d n).Realization → M) (p : M) :=
  univ.filter (fun a : Fin r → Fin n => ∃ x, x.val.support ⊆ partialTransversal e a ∧ f x = p)

@[simp] theorem mem_lowerTypeHit {e : Fin r ↪ Fin (d+1)}
    {f : (complex d n).Realization → M} {p : M} {a : Fin r → Fin n} :
    a ∈ lowerTypeHit e f p ↔ ∃ x, x.val.support ⊆ partialTransversal e a ∧ f x = p := by
  simp [lowerTypeHit]

/-- All original faces with exactly r vertices mapping over a given point. -/
def lowerFaceHit (f : (complex d n).Realization → M) (p : M) (r : ℕ) :=
  (facesFin (multipartite (Fin (d+1)) (Fin n)) r).filter
    fun s => ∃ x, x.val.support ⊆ s ∧ f x = p

/-- The mod-two indicator of whether a closed face maps over a point. -/
def faceHitIndicator (f : (complex d n).Realization → M) (p : M)
    (s : Finset (Vert d n)) : ZMod 2 :=
  if ∃ x, x.val.support ⊆ s ∧ f x = p then 1 else 0

theorem normalizedNorm_faceHitIndicator (f : (complex d n).Realization → M)
    (p : M) (r : ℕ) :
    (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
      (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) =
        (#(lowerFaceHit f p r):ℝ) / #(facesFin (multipartite (Fin (d+1)) (Fin n)) r) := by
  have he : (facesFin (multipartite (Fin (d+1)) (Fin n)) r).filter
      (fun s => faceHitIndicator f p s ≠ 0) = lowerFaceHit f p r := by
    ext s
    simp [lowerFaceHit, faceHitIndicator]
  rw [normalizedNorm_norm, he]

theorem card_partialTransversal (e : Fin r ↪ Fin (d+1)) (a : Fin r → Fin n) :
    #(partialTransversal e a) = r := by
  rw [partialTransversal, card_image_of_injective _ (fun i j hij => e.injective (congrArg Prod.fst hij))]
  simp

theorem partialTransversal_subset {e : Fin r ↪ Fin (d+1)} (a : Fin (d+1) → Fin n) :
    partialTransversal e (a ∘ e) ⊆ transversal a := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.1 hv
  simp [transversal]

/-- A box on a nonempty set of colors extends freely to a box of top faces. -/
theorem extend_partial_box {e : Fin r ↪ Fin (d+1)} (hr : 0 < r)
    {f : (complex d n).Realization → M} {p : M}
    {v : Fin r → Fin t → Fin n} (hv : ∀ i, Function.Injective (v i))
    (hb : v ∈ boxArrays (lowerTypeHit e f p) t) :
    HasBox (hitIn f p) t := by
  have hn : t ≤ n := by
    simpa using Fintype.card_le_of_injective (v ⟨0,hr⟩) (hv ⟨0,hr⟩)
  obtain ⟨w⟩ : Nonempty (Fin t ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let u : Fin (d+1) → Fin t → Fin n := Function.extend e v (fun _ => w)
  have he (i : Fin r) : u (e i) = v i := e.injective.extend_apply _ _ _
  refine ⟨u, ?_, mem_boxArrays.2 ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [he]
      exact hv j
    · rw [show u i = w from Function.extend_apply' _ _ _ hi]
      exact w.injective
  · intro g
    have hm : (fun i => v i (g (e i))) ∈ lowerTypeHit e f p :=
      mem_boxArrays.1 hb (g ∘ e)
    obtain ⟨x,hx,hfx⟩ := mem_lowerTypeHit.1 hm
    refine (mem_hitIn _ _ _).2 ⟨x,hx.trans ?_,hfx⟩
    let a (i : Fin (d+1)) := u i (g i)
    have hcomp : (fun i => v i (g (e i))) = a ∘ e := by
      funext i
      simp [a,he]
    rw [hcomp]
    exact partialTransversal_subset a

/-- All color types of the same face cardinality have the same number of faces.
A dense lower-face hitting family therefore contains one color type with at
least the same density. -/
theorem exists_dense_lowerType_of_dense_lowerFaces (hr : r ≤ d+1)
    (f : (complex d n).Realization → M) (p : M) {δ : ℝ}
    (hden : δ * (#(facesFin (multipartite (Fin (d+1)) (Fin n)) r):ℝ) ≤ #(lowerFaceHit f p r)) :
    ∃ e : Fin r ↪ Fin (d+1), δ * (n:ℝ)^r ≤ #(lowerTypeHit e f p) := by
  classical
  let A := lowerFaceHit f p r
  let C := (univ : Finset (Fin (d+1))).powersetCard r
  let φ (s : Finset (Vert d n)) := s.image Prod.fst
  have hmap : ∀ s ∈ A, φ s ∈ C := by
    intro s hs
    obtain ⟨⟨hm,hc⟩,_⟩ := (mem_filter.1 hs).imp_left mem_facesFin.1
    exact mem_powersetCard.2 ⟨subset_univ _, (card_image_of_injOn hm).trans hc⟩
  have hC : C.card = (d+1).choose r := by simp [C]
  have hCne : C.Nonempty := card_pos.1 (hC ▸ Nat.choose_pos hr)
  have hden' : δ * (n:ℝ)^r * C.card ≤ A.card := by
    rw [card_facesFin_multipartite] at hden
    rw [hC]
    simp only [Fintype.card_fin] at hden
    push_cast at hden ⊢
    convert hden using 1
    ring
  obtain ⟨S,hS,hfiber⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A) (t := C) (f := φ) (b := δ * (n:ℝ)^r) hmap hCne
      (by rw [nsmul_eq_mul, mul_comm]; exact hden')
  have hS' : #S = r := (mem_powersetCard.1 hS).2
  let e₀ : Fin r ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S |>.trans hS')).symm
  let e : Fin r ↪ Fin (d+1) := e₀.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have he (i : Fin r) : e i ∈ S := (e₀ i).2
  have hsub : A.filter (fun s => φ s = S) ⊆ (lowerTypeHit e f p).image (partialTransversal e) := by
    intro s hs
    obtain ⟨hsA, hφ⟩ := mem_filter.1 hs
    obtain ⟨⟨_,hc⟩,hhit⟩ := (mem_filter.1 hsA).imp_left mem_facesFin.1
    have hverts (i : Fin r) : ∃ j : Fin n, (e i,j) ∈ s := by
      have hsi : e i ∈ s.image Prod.fst := by
        change e i ∈ φ s
        rw [hφ]
        exact he i
      obtain ⟨v,hv,heq⟩ := mem_image.1 hsi
      exact ⟨v.2, by rwa [← heq, Prod.eta]⟩
    choose a ha using hverts
    have sub : partialTransversal e a ⊆ s := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.1 hv
      exact ha i
    have hea : partialTransversal e a = s := eq_of_subset_of_card_le sub (by rw [card_partialTransversal,hc])
    refine mem_image.2 ⟨a, ?_, hea⟩
    simpa [lowerTypeHit, hea] using hhit
  refine ⟨e, hfiber.trans ?_⟩
  exact_mod_cast (card_le_card hsub).trans card_image_le

end TopComb.TopologicalPach
