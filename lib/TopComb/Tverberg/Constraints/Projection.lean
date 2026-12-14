module

public import TopComb.Prescribable.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-!
# Vertex projections and j-wise disjoint faces

A map on vertices induces an affine map on barycentric coordinates by summing
the mass in each fiber. If each fiber has fewer than `j` vertices, images of
pairwise disjoint faces are `j`-wise disjoint. The projection from a join of
`j - 1` copies of a simplex is the principal application.
-/

noncomputable section

open Set Finset
open scoped BigOperators

namespace TopComb

/-- The affine map induced by an arbitrary map on the vertices of two simplices. -/
def mapVertices {M N : ℕ} (q : Fin (M + 1) → Fin (N + 1))
    (x : Fin (M + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun v => ∑ w ∈ Finset.univ.filter (fun w => q w = v), x w

theorem continuous_mapVertices {M N : ℕ} (q : Fin (M + 1) → Fin (N + 1)) :
    Continuous (mapVertices q) := by
  unfold mapVertices
  fun_prop

theorem sum_mapVertices {M N : ℕ} (q : Fin (M + 1) → Fin (N + 1))
    (x : Fin (M + 1) → ℝ) : ∑ v, mapVertices q x v = ∑ w, x w :=
  Finset.sum_fiberwise Finset.univ q x

theorem mapVertices_mem_Simplex {M N : ℕ} (q : Fin (M + 1) → Fin (N + 1))
    {x : Fin (M + 1) → ℝ} (hx : x ∈ Simplex M) : mapVertices q x ∈ Simplex N :=
  ⟨fun _v => Finset.sum_nonneg (fun w _ => hx.1 w), (sum_mapVertices q x).trans hx.2⟩

theorem mapVertices_mem_face {M N : ℕ} (q : Fin (M + 1) → Fin (N + 1))
    {s : Finset (Fin (M + 1))} {x : Fin (M + 1) → ℝ} (hx : x ∈ face s) :
    mapVertices q x ∈ face (s.image q) := by
  classical
  refine ⟨mapVertices_mem_Simplex q hx.1, ?_⟩
  intro v hv
  by_contra himage
  have hzero : mapVertices q x v = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    apply notMem_supp.mp
    intro hws
    exact himage (Finset.mem_image.mpr ⟨w, hx.2 hws, (Finset.mem_filter.mp hw).2⟩)
  exact (mem_supp.mp hv) hzero

/-- Affine maps commute with a vertex projection. -/
theorem affMap_mapVertices {M N d : ℕ} (q : Fin (M + 1) → Fin (N + 1))
    (p : Fin (N + 1) → Fin d → ℝ) (x : Fin (M + 1) → ℝ) :
    affMap p (mapVertices q x) = affMap (p ∘ q) x := by
  classical
  unfold affMap mapVertices
  calc
    _ = ∑ v, ∑ w ∈ Finset.univ.filter (fun w => q w = v), x w • p (q w) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    _ = _ := Finset.sum_fiberwise Finset.univ q (fun w => x w • p (q w))

/-- Common images are preserved when faces are projected along a vertex map. -/
theorem ImagesMeet.mapVertices {r M N d : ℕ}
    (q : Fin (M + 1) → Fin (N + 1))
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (M + 1))}
    (h : ImagesMeet (f ∘ mapVertices q) σ) :
    ImagesMeet f (fun i => (σ i).image q) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy i
  exact ⟨TopComb.mapVertices q x, mapVertices_mem_face q hx, hxy⟩

/-- Every subfamily containing at least `j` faces has empty common intersection. -/
def JWise {r N : ℕ} (j : ℕ) (σ : Fin r → Finset (Fin (N + 1))) : Prop :=
  ∀ J : Finset (Fin r), j ≤ J.card → (⋂ i ∈ J, (σ i : Set (Fin (N + 1)))) = ∅

/-- Projecting disjoint faces through fibers of size less than `j` gives
`j`-wise disjoint faces. -/
theorem JWise.image_of_fiber_card_lt {r M N j : ℕ}
    (q : Fin (M + 1) → Fin (N + 1))
    (hq : ∀ v, (Finset.univ.filter (fun w => q w = v)).card < j)
    {σ : Fin r → Finset (Fin (M + 1))}
    (hdisj : ∀ i k, i ≠ k → Disjoint (σ i) (σ k)) :
    JWise j (fun i => (σ i).image q) := by
  classical
  intro J hJ
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hall : ∀ i : J, ∃ w, w ∈ σ i ∧ q w = v := by
    intro i
    exact Finset.mem_image.mp (Set.mem_iInter₂.mp hv i i.property)
  choose w hw hqw using hall
  let w' : J → {w // w ∈ Finset.univ.filter (fun w => q w = v)} :=
    fun i => ⟨w i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqw i⟩⟩
  have hinj : Function.Injective w' := by
    intro i k hik
    apply Subtype.ext
    by_contra hne
    have heq : w i = w k := congrArg Subtype.val hik
    exact Finset.disjoint_left.mp (hdisj i k hne) (hw i) (heq ▸ hw k)
  have hcard : J.card ≤ (Finset.univ.filter (fun w => q w = v)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective w' hinj
  exact (not_lt_of_ge (hJ.trans hcard)) (hq v)

/-- The vertices of the join of `t` copies of `Δ_N`, indexed as a simplex. -/
def joinVertexEquiv (N t : ℕ) (ht : 0 < t) :
    Fin ((N + 1) * t - 1 + 1) ≃ Fin (N + 1) × Fin t :=
  (finCongr (show (N + 1) * t - 1 + 1 = (N + 1) * t by
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos N) ht)))).trans
    finProdFinEquiv.symm

/-- Forget which copy of the original simplex a join vertex belongs to. -/
def joinVertex (N t : ℕ) (ht : 0 < t) :
    Fin ((N + 1) * t - 1 + 1) → Fin (N + 1) :=
  fun v => (joinVertexEquiv N t ht v).1

theorem joinVertex_fiber_card_le (N t : ℕ) (ht : 0 < t) (v : Fin (N + 1)) :
    (Finset.univ.filter (fun w => joinVertex N t ht w = v)).card ≤ t := by
  classical
  have hle := Finset.card_le_card_of_injOn
    (f := fun w => (joinVertexEquiv N t ht w).2)
    (s := Finset.univ.filter (fun w => joinVertex N t ht w = v))
    (t := (Finset.univ : Finset (Fin t)))
    (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb heq
      apply (joinVertexEquiv N t ht).injective
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq)
  simpa using hle

theorem jWise_join_image {r N j : ℕ} (hj : 2 ≤ j)
    {σ : Fin r → Finset (Fin ((N + 1) * (j - 1) - 1 + 1))}
    (hdisj : ∀ i k, i ≠ k → Disjoint (σ i) (σ k)) :
    JWise j (fun i => (σ i).image (joinVertex N (j - 1) (by omega))) := by
  apply JWise.image_of_fiber_card_lt _ (fun v => ?_) hdisj
  exact (joinVertex_fiber_card_le N (j - 1) (by omega) v).trans_lt (by omega)

end TopComb
