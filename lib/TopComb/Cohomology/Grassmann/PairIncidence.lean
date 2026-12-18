module

public import TopComb.ProjectiveConf.Flag
public import TopComb.Cohomology.Grassmann.ExactHeight
public import TauCeti.Topology.Grassmannian.Tautological

public section

/-!
# Incidence of lines and planes

An ordered pair of orthogonal lines is determined by its span and the first line.
Conversely, each line in a two-plane extends to such a pair in that plane.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti ProjectiveConf Examples Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

private lemma pair_orthogonal {u v : Sphere n} (h : proj₂ n (u, v) ∈ Fl n) :
    ⟪u.val, v.val⟫ = 0 := by
  change cosSq n (proj₂ n (u, v)) = 0 at h
  rwa [cosSq_proj₂, sq_eq_zero_iff] at h

/-- Unit representatives of orthogonal lines form a frame spanning their Euclidean plane. -/
lemma pair_span (u v : Sphere n) (h : proj₂ n (u, v) ∈ Fl n) :
    ∃ g : finiteFullRankFrame ℝ 2 (n+1),
      g.val = ![(EuclideanSpace.equiv _ ℝ) u.val, (EuclideanSpace.equiv _ ℝ) v.val] ∧
      (finiteGrassmannian.frameSpan g).toEuclidean = Submodule.span ℝ {u.val, v.val} := by
  let w : Fin 2 → Vec n := ![u.val, v.val]
  have hw : LinearIndependent ℝ w := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hi
      have ho : ⟪w i, w i⟫ = 1 := by
        fin_cases i
        · exact inner_self_sphere u
        · exact inner_self_sphere v
      simp [hi] at ho
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact pair_orthogonal h
      · exact inner_eq_zero_symm.mp (pair_orthogonal h)
      · exact (hij rfl).elim
  let e := (EuclideanSpace.equiv (Fin (n+1)) ℝ).toLinearEquiv
  let g : finiteFullRankFrame ℝ 2 (n+1) := ⟨e ∘ w, hw.map' _ e.ker⟩
  refine ⟨g, ?_, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · rw [finiteGrassmannian.toEuclidean_frameSpan]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | hx)
      · exact ⟨0, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact ⟨1, rfl⟩

private lemma pair_unique (u v w : Sphere n) (hv : proj₂ n (u, v) ∈ Fl n)
    (hw : proj₂ n (u, w) ∈ Fl n) (hm : w.val ∈ Submodule.span ℝ {u.val, v.val}) :
    projection n v = projection n w := by
  obtain ⟨a, b, he⟩ := Submodule.mem_span_pair.mp hm
  have ha := pair_orthogonal hw
  rw [← he, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_self_sphere,
    pair_orthogonal hv, mul_one, mul_zero, add_zero] at ha
  rw [ha, zero_smul, zero_add] at he
  have hb := congrArg norm he
  rw [norm_smul, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w, mul_one,
    Real.norm_eq_abs] at hb
  symm
  apply (projection_eq_iff _ _).mpr
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with rfl | rfl
  · rw [one_smul] at he
    exact Or.inl (Subtype.ext he.symm)
  · rw [neg_one_smul] at he
    exact Or.inr (Subtype.ext he.symm)

private lemma pair_extend (p : RGr 2 (n+1)) (u : Sphere n) (hu : u.val ∈ p.toEuclidean) :
    ∃ v : Sphere n, v.val ∈ p.toEuclidean ∧ proj₂ n (u, v) ∈ Fl n := by
  have h : ¬ p.toEuclidean ≤ ℝ ∙ u.val := by
    intro hle
    have hdim := Submodule.finrank_mono hle
    have hu0 : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
    rw [finiteGrassmannian.finrank_toEuclidean, finrank_span_singleton hu0] at hdim
    exact absurd hdim (by decide)
  obtain ⟨w, hw, hw'⟩ := Set.not_subset.mp h
  let z := w - ⟪u.val, w⟫ • u.val
  have hz : z ≠ 0 := by
    intro hz
    apply hw'
    exact Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp hz).symm⟩
  let v : Sphere n := ⟨‖z‖⁻¹ • z, by simp [norm_smul, norm_ne_zero_iff.mpr hz]⟩
  refine ⟨v, p.toEuclidean.smul_mem _ (p.toEuclidean.sub_mem hw (p.toEuclidean.smul_mem _ hu)), ?_⟩
  change cosSq n (proj₂ n (u, v)) = 0
  rw [cosSq_proj₂, sq_eq_zero_iff]
  change ⟪u.val, ‖z‖⁻¹ • z⟫ = 0
  simp [z, real_inner_smul_right, inner_sub_right]

/-- Sending an orthogonal pair of lines to its plane and first line is injective,
and the image consists of all lines incident with their planes. -/
theorem pair_incidence (f : C(Fl n, RGr 2 (n+1)))
    (hf : ∀ (u v : Sphere n) (h : proj₂ n (u,v) ∈ Fl n) (g : finiteFullRankFrame ℝ 2 (n+1)),
      g.val = ![(EuclideanSpace.equiv _ ℝ) u.val, (EuclideanSpace.equiv _ ℝ) v.val] →
      f ⟨proj₂ n (u,v),h⟩ = finiteGrassmannian.frameSpan g) :
    (Function.Injective fun z : Fl n => (f z, z.val.1)) ∧
    ∀ (p : RGr 2 (n+1)) (u : Sphere n),
      u.val ∈ p.toEuclidean ↔ ∃ z : Fl n, f z = p ∧ z.val.1 = projection n u := by
  have span_eq (u v : Sphere n) (h : proj₂ n (u,v) ∈ Fl n) :
      (f ⟨proj₂ n (u,v), h⟩).toEuclidean = Submodule.span ℝ {u.val, v.val} := by
    obtain ⟨g, hg, hspan⟩ := pair_span u v h
    rw [hf u v h g hg, hspan]
  constructor
  · rintro ⟨⟨a,b⟩, hab⟩ ⟨⟨c,d⟩, hcd⟩ h
    change (f ⟨(a,b), hab⟩, a) = (f ⟨(c,d), hcd⟩, c) at h
    obtain ⟨hp, rfl⟩ := Prod.mk.inj h
    obtain ⟨u, rfl⟩ := (isOpenQuotientMap_projection n).surjective a
    obtain ⟨v, rfl⟩ := (isOpenQuotientMap_projection n).surjective b
    obtain ⟨w, rfl⟩ := (isOpenQuotientMap_projection n).surjective d
    refine Subtype.ext (Prod.ext rfl (pair_unique u v w hab hcd ?_))
    change f ⟨proj₂ n (u, v), hab⟩ = f ⟨proj₂ n (u, w), hcd⟩ at hp
    rw [← span_eq u v hab, hp, span_eq u w hcd]
    exact Submodule.subset_span (by simp)
  · intro p u
    constructor
    · intro hu
      obtain ⟨v, hv, h⟩ := pair_extend p u hu
      refine ⟨⟨proj₂ n (u,v), h⟩, ?_, rfl⟩
      apply finiteGrassmannian.toEuclidean_injective
      apply Submodule.eq_of_le_of_finrank_le _ (by simp)
      rw [span_eq u v h]
      apply Submodule.span_le.mpr
      rintro x (rfl | hx)
      · exact hu
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact hv
    · rintro ⟨⟨⟨a,b⟩, hab⟩, hp, ha⟩
      change a = projection n u at ha
      subst a
      obtain ⟨v, rfl⟩ := (isOpenQuotientMap_projection n).surjective b
      change f ⟨proj₂ n (u, v), hab⟩ = p at hp
      rw [← hp, span_eq u v hab]
      exact Submodule.subset_span (by simp)

end TopComb.Geometry
