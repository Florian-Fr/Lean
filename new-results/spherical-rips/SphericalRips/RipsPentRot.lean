import SphericalRips.RipsPentRec

/-!
# Orthogonal equivariance of the pentagon-free recovery `R⁰`

Manuscript, Section `sec:second`: "`R⁰` is equivariant under orthogonal maps". A linear isometry
`L` of `ℝ^d` acts on weighted tuples by `(x, p) ↦ (L ∘ x, p)`. It preserves the band, positive
dependences and positive bases (`isPosBasis_iso`), hence pentagon-freeness and the colorings of
Lemma `lem:colors`, and it commutes with masses, means and the polar factor (`frameRegU_iso`):

* `recVec_iso`: `recVec c (L ∘ x) p = L ∘ recVec c x p` for a coloring of the support (labeled
  form: the vertex of color `k` moves with `L`);
* `balLabIso`, `BLaw.iso`: the action on `B⁰_N(t)`;
* `recF_iso`: for every linear isometry `L ∈ O(d)`, `R⁰` of the moved weighted tuple is the
  law of the moved labelled simplex (labelled form);
* `recZero_rotate`: on `Q_d` the equivariance is stated for `g ∈ SO(d)` only,
  `R⁰(g · μ) = g · R⁰(μ)`, where `SO(d)` acts on `Q_d` by `rotateLaw` (library); the
  `O(d)`-equivariance is available only in the labelled forms `recVec_iso` and `recF_iso`.
-/

noncomputable section

open Finset Topology Filter Real
open scoped RealInnerProductSpace
open TopComb TopComb.CriticalSphere TopComb.Rips.Plateau TopComb.Discontinuity
open TopComb.CriticalSphere.RegularFrame

namespace SphericalRips.Law

/-! ## Invariance of the combinatorics -/

section Inv

variable {m : ℕ} {ι : Type*} (L : Eu m →ₗᵢ[ℝ] Eu m) {x : ι → Eu m}

theorem isBal_iso {S : Finset ι} {p : ι → ℝ} :
    IsBal (fun i => L (x i)) S p ↔ IsBal x S p := by
  have h : ∑ i ∈ S, p i • L (x i) = L (∑ i ∈ S, p i • x i) := by simp [map_sum, map_smul]
  simp only [IsBal, h, map_eq_zero_iff L L.injective]

theorem depSub_iso (S : Finset ι) : depSub (fun i => L (x i)) S = depSub x S := by
  ext δ
  have h : ∑ i ∈ S, δ i • L (x i) = L (∑ i ∈ S, δ i • x i) := by simp [map_sum, map_smul]
  change ((∀ i, i ∉ S → δ i = 0) ∧ ∑ i ∈ S, δ i = 0 ∧ ∑ i ∈ S, δ i • L (x i) = 0) ↔
    ((∀ i, i ∉ S → δ i = 0) ∧ ∑ i ∈ S, δ i = 0 ∧ ∑ i ∈ S, δ i • x i = 0)
  rw [h, map_eq_zero_iff L L.injective]

/-- Linear isometries preserve positive bases. -/
theorem isPosBasis_iso [DecidableEq ι] {B : Finset ι} :
    IsPosBasis (fun i => L (x i)) B ↔ IsPosBasis x B := by
  simp only [IsPosBasis, depSub_iso, isBal_iso]

theorem fewVerts_iso {S : Finset ι} : FewVerts (fun i => L (x i)) S ↔ FewVerts x S := by
  classical
  have h : ∀ T, vertSupps (fun i => L (x i)) S T = vertSupps x S T := fun T => by
    ext B; simp only [mem_vertSupps, IsVert, isBal_iso]
  simp only [FewVerts, h]

theorem mem_bandTup_iso {α : ℝ} : (fun i => L (x i)) ∈ bandTup m ι α ↔ x ∈ bandTup m ι α := by
  simp only [bandTup, Set.mem_ofPred_eq, IsUnit, PairBound, LinearIsometry.norm_map,
    LinearIsometry.inner_map_map]

/-- Linear isometries preserve pentagon-freeness of tuples in the band. -/
theorem pentFree_iso [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : BandParam m α)
    (hx : x ∈ bandTup m ι α) :
    PentFreePts (univ.image fun i => L (x i)) ↔ PentFreePts (univ.image x) := by
  rw [pentFree_iff_fewVerts_of_mem hα ((mem_bandTup_iso L).mpr hx),
    pentFree_iff_fewVerts_of_mem hα hx, fewVerts_iso]

end Inv

/-! ## Equivariance of the recovered simplex -/

section Rec

variable {n N : ℕ} (L : Eu (n + 1) →ₗᵢ[ℝ] Eu (n + 1))

theorem colMom_iso (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (k : Fin (n + 2)) : colMom c (fun i => L (x i)) p k = L (colMom c x p k) := by
  simp only [colMom, map_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem colCen_iso (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ) :
    colCen c (fun i => L (x i)) p = fun k => L (colCen c x p k) := by
  funext k
  simp only [colCen, colMean, colMom_iso, map_sub, map_smul, map_sum]

/-- **Labeled equivariance**: the vertex of color `k` of the recovered simplex moves with `L`. -/
theorem recVec_iso {c : Fin N → Fin (n + 2)} {x : Fin N → Eu (n + 1)} {p : Fin N → ℝ}
    (hp : IsBal x univ p) (hc : SptCol x p c) :
    recVec c (fun i => L (x i)) p = fun k => L (recVec c x p k) := by
  funext k
  rw [recVec, colCen_iso]
  exact frameRegU_iso L (spans_colCen hp hc) k

theorem sptCol_iso {c : Fin N → Fin (n + 2)} {x : Fin N → Eu (n + 1)} {p : Fin N → ℝ}
    (hc : SptCol x p c) : SptCol (fun i => L (x i)) p c :=
  IsColoring.congr hc fun _ _ => (isPosBasis_iso L).symm

variable {α : ℝ}

/-- The action of a linear isometry on weighted tuples. -/
def balLabIso (hα : BandParam (n + 1) α) :
    C(BalLab (n + 1) N α PentFreePts, BalLab (n + 1) N α PentFreePts) :=
  ⟨fun z => ⟨(fun i => L (z.1.1 i), z.1.2), (mem_bandTup_iso L).mpr z.2.1,
    (pentFree_iso L hα z.2.1).mpr z.2.2.1, (isBal_iso L).mpr z.2.2.2⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
      (continuous_snd.comp continuous_subtype_val)) _
    exact L.continuous.comp ((continuous_apply i).comp (continuous_fst.comp
      continuous_subtype_val))⟩

theorem lawKey_iso (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) :
    lawKey ((fun i => L (z.1 i)), z.2) = (lawKey z).map fun a => (L a.1, a.2) := by
  simp only [lawKey, Multiset.filter_map, Multiset.map_map]
  rfl

/-- The action of a linear isometry on `B⁰_N(t)`. -/
def BLaw.iso (hα : BandParam (n + 1) α) :
    C(BLaw (n + 1) N α PentFreePts, BLaw (n + 1) N α PentFreePts) :=
  BLaw.lift ((⟨BLaw.mk, BLaw.continuous_mk⟩ :
    C(BalLab (n + 1) N α PentFreePts, BLaw (n + 1) N α PentFreePts)).comp (balLabIso L hα))
    fun z z' h => BLaw.mk_eq_mk_iff.mpr (by
      change lawKey ((fun i => L (z.1.1 i)), z.1.2) = lawKey ((fun i => L (z'.1.1 i)), z'.1.2)
      rw [lawKey_iso, lawKey_iso, h])

@[simp] theorem BLaw.iso_mk (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    BLaw.iso L hα (BLaw.mk z) = BLaw.mk (balLabIso L hα z) := rfl

/-- The labelled simplex moved by `L`. -/
def isoLab (b : LabelledSimplex n (Fin (n + 2))) : LabelledSimplex n (Fin (n + 2)) :=
  ⟨fun k => toSph (L (b.vertex k : Eu (n + 1))) (by rw [L.norm_map]; exact AngSphere.coe_norm _),
    fun i j hij => by
      simp only [coe_toSph, LinearIsometry.inner_map_map]; exact b.inner_vertex hij⟩

/-- **Equivariance of `R⁰` on weighted tuples.** -/
theorem recF_iso (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    recF hα (balLabIso L hα z) =
      LabelledSimplex.law (card_fin_vert n) (isoLab L (recLab hα z)) := by
  have hc := sptCol_recCol hα z
  rw [recF_eq hα (balLabIso L hα z) (sptCol_iso L hc)]
  congr 1
  refine LabelledSimplex.ext fun k => AngSphere.ext ?_
  rw [mkLab_vertex]
  change recVec (recCol z.1) (fun i => L (z.1.1 i)) z.1.2 k = L (recVec (recCol z.1) z.1.1 z.1.2 k)
  rw [recVec_iso L z.2.2.2 hc]

/-- Rotating a labelled simplex rotates its law. -/
theorem law_isoLab_rotate (g : Rotation n) (b : LabelledSimplex n (Fin (n + 2))) :
    LabelledSimplex.law (card_fin_vert n) (isoLab (rotationIsometry g) b) =
      rotateLaw g (LabelledSimplex.law (card_fin_vert n) b) := by
  classical
  refine zeroMean_eq_of_support_eq ?_
  rw [support_rotateLaw, LabelledSimplex.support_law, LabelledSimplex.support_law, image_image]
  refine image_congr fun k _ => AngSphere.ext ?_
  rfl

/-- **Equivariance of `R⁰` on `Q_d` under `SO(d)`** (manuscript, `sec:second`, which states
it for `O(d)`; the `O(d)` form is `recF_iso` on weighted tuples): for every rotation
`g ∈ SO(d)` and every law `μ ∈ B'⁰_N(t)`, `R⁰(g · μ) = g · R⁰(μ)`. -/
theorem recZero_rotate (hα : BandParam (n + 1) α) (g : Rotation n)
    (q : BLaw (n + 1) N α PentFreePts) :
    recZero hα (BLaw.iso (rotationIsometry g) hα q) = rotateLaw g (recZero hα q) := by
  induction q using BLaw.ind with
  | h z =>
  rw [BLaw.iso_mk, recZero_mk, recZero_mk, recF_iso, law_isoLab_rotate]
  rfl

end Rec

end SphericalRips.Law
