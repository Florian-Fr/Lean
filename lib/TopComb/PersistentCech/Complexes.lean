module

public import TopComb.PersistentCech.Snap
public import TopComb.Persistence.GeometricComplexes

/-!
# Closed Čech and Vietoris–Rips complexes

A map moving vertices by at most the difference of the radii is contiguous to the inclusion.
For Čech complexes, the point witnessing a common intersection of the smaller balls works for
the enlarged family too. For Vietoris–Rips complexes the triangle inequality gives the result
with the diameter threshold twice the radius. See Sections 3–4 of arXiv:2409.05241.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Persistence TopComb.SetChain

namespace TopComb.PersistentCech

variable {E : Type*} [PseudoMetricSpace E] (S : Finset E) {s t : ℝ}

/-- The Čech complex of the closed balls of radius `r` with centers in `S` and witnesses
anywhere in the ambient space. -/
abbrev cech (r : ℝ) : PreAbstractSimplicialComplex S :=
  ambientCechComplex (S : Set E) Set.univ r

/-- Vietoris–Rips complex with diameter threshold `2r`. -/
abbrev rips (r : ℝ) : PreAbstractSimplicialComplex S :=
  ripsComplex dist (2 * r)

theorem cech_mono (h : s ≤ t) : cech S s ≤ cech S t := monotone_dowkerComplex _ h

theorem rips_mono (h : s ≤ t) : rips S s ≤ rips S t :=
  monotone_ripsComplex _ (mul_le_mul_of_nonneg_left h (by norm_num))

/-- Every Čech simplex at scale `t` has diameter at most `2t`. -/
theorem cech_le_rips (t : ℝ) : cech S t ≤ rips S t := by
  rintro σ ⟨hne, w, hw⟩
  refine ⟨hne, fun x hx y hy => ?_⟩
  rw [two_mul]
  exact (dist_triangle_right (x : E) (y : E) (w : E)).trans (add_le_add (hw x hx) (hw y hy))

section Contiguity

variable {S} [DecidableEq S] {q : S → S}

/-- A face and its image together form a face after increasing the radius by the
displacement bound. This is the Čech contiguity condition after Corollary 5 of
arXiv:2409.05241. -/
theorem cech_union (h : s ≤ t) (hq : ∀ x, dist x (q x) ≤ t - s) :
    ∀ σ ∈ cech S s, σ ∪ σ.image q ∈ cech S t := by
  rintro σ ⟨hne, w, hw⟩
  refine ⟨hne.mono subset_union_left, w, fun x hx => ?_⟩
  rcases mem_union.1 hx with hx | hx
  · exact (hw x hx).trans h
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  have h₁ : dist (y : E) (q y : E) ≤ t - s := hq y
  have h₂ : dist (y : E) (w : E) ≤ s := hw y hy
  change dist (q y : E) (w : E) ≤ t
  exact (dist_triangle_left _ _ (y : E)).trans
    ((add_le_add h₁ h₂).trans (sub_add_cancel t s).le)

/-- The corresponding union condition for Vietoris–Rips complexes, as in the remark
after Corollary 5 of arXiv:2409.05241. -/
theorem rips_union (h : s ≤ t) (hq : ∀ x, dist x (q x) ≤ t - s) :
    ∀ σ ∈ rips S s, σ ∪ σ.image q ∈ rips S t := by
  rintro σ ⟨hne, hd⟩
  have hclose (x : S) (hx : x ∈ σ ∪ σ.image q) : ∃ y ∈ σ, dist y x ≤ t - s := by
    rcases mem_union.1 hx with hx | hx
    · exact ⟨x, hx, by rw [dist_self]; exact sub_nonneg.2 h⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact ⟨y, hy, hq y⟩
  refine ⟨hne.mono subset_union_left, fun x hx y hy => ?_⟩
  obtain ⟨a, ha, hax⟩ := hclose x hx
  obtain ⟨b, hb, hby⟩ := hclose y hy
  linarith [hd a ha b hb, dist_triangle_left x y a, dist_triangle a b y]

end Contiguity

section Homology

variable {S} [LinearOrder S] {q : S → S} (R : Type*) [CommRing R]

/-- **Lemma 4 of arXiv:2409.05241** for a choice of cell representatives. If two homology
classes agree after snapping, their images agree in the larger Čech complex. -/
theorem inclusion_eq_of_snap_eq (h : s ≤ t) (hq : ∀ x, dist x (q x) ≤ t - s) {p : ℕ}
    {a b : RedHom R (augFaces (cech S s)) p}
    (hab : snapMap R (cech S s) q p a = snapMap R (cech S s) q p b) :
    inclusion R (cech_mono S h) p a = inclusion R (cech_mono S h) p b := by
  rw [inclusion_eq_comp_snap R (cech_mono S h) (cech_union h hq), LinearMap.comp_apply,
    LinearMap.comp_apply, hab]

/-- **Lemma 4 of arXiv:2409.05241** on cycles. The difference of two cycles with the
same image chain bounds in the larger Čech complex. -/
theorem sub_mem_boundaries_of_snap_eq (h : s ≤ t) (hq : ∀ x, dist x (q x) ≤ t - s) {p : ℕ}
    (a b : cycles R (augFaces (cech S s)) p) (hab : chainMap R q a = chainMap R q b) :
    a.val - b.val ∈ boundaries R (augFaces (cech S t)) p := by
  have he : snapMap R (cech S s) q p (homClass R _ p a) =
      snapMap R (cech S s) q p (homClass R _ p b) := by
    rw [snapMap, RedHom.simplicialMap_homClass, RedHom.simplicialMap_homClass]
    exact congrArg (homClass R _ p) (Subtype.ext hab)
  have h' := inclusion_eq_of_snap_eq R h hq he
  rw [inclusion, RedHom.simplicialMap_homClass, RedHom.simplicialMap_homClass,
    homClass_eq_iff] at h'
  simpa only [chainMap_id] using h'

/-- **Corollary 5 of arXiv:2409.05241** for a choice of cell representatives moving each
point by at most `t - s`. -/
theorem cech_persistentBetti_le_snap (k : Type*) [Field k] (h : s ≤ t)
    (hq : ∀ x, dist x (q x) ≤ t - s) (p : ℕ) :
    persistentBetti k (cech_mono S h) p ≤
      Module.finrank k (RedHom k (augFaces ((cech S s).map q)) p) :=
  persistentBetti_le_snap k _ (cech_union h hq) p

end Homology

/-- The persistent reduced Betti number in degree `p` between radii `s` and `t` in the closed
Čech filtration. A well-order orients the simplices. -/
def cechBetti (k : Type*) [Field k] (S : Finset E) (s t : ℝ) (h : s ≤ t) (p : ℕ) : ℕ :=
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  persistentBetti k (cech_mono S h) p

/-- The persistent reduced Betti number for the corresponding Vietoris–Rips inclusion. -/
def ripsBetti (k : Type*) [Field k] (S : Finset E) (s t : ℝ) (h : s ≤ t) (p : ℕ) : ℕ :=
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  persistentBetti k (rips_mono S h) p

end TopComb.PersistentCech
