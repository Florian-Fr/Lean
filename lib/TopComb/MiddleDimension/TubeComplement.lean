module

public import TopComb.MiddleDimension.SphereProducts

@[expose] public section

/-!
# The homology of the complement of a sphere with a tube

Let `φ : Sⁱ × ℝˡ⁺¹ → X` be the tube of an embedded sphere and let `U = X ∖ φ(Sⁱ × 0)`.

* `TopComb.MiddleDimension.link`: the map `Sⁱ × Sˡ → U`, `(x, y) ↦ φ(x, y)`;
* `TopComb.MiddleDimension.exists_homMap_link`: a class of `U` that vanishes in `X` is the image of
  a class of `Sⁱ × Sˡ`;
* `TopComb.MiddleDimension.eq_zero_of_homMap_link`: if `Hₙ₊₁(X; ℤ) = 0`, a class in
  `Hₙ(Sⁱ × Sˡ; ℤ)` is zero if it vanishes in `U` and in `Sⁱ`.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology TopologicalSpace Metric Function
open TopComb.FramedSurgery TopComb.FramedManifolds

namespace TopComb.MiddleDimension

section Cover

variable {X : Type} [TopologicalSpace X]

theorem biprod_apply_eq_zero {A B : ModuleCat.{0} ℤ} (x : (A ⊞ B : ModuleCat.{0} ℤ))
    (h₁ : (biprod.fst : A ⊞ B ⟶ A) x = 0) (h₂ : (biprod.snd : A ⊞ B ⟶ B) x = 0) : x = 0 := by
  have h := ConcreteCategory.congr_hom (biprod.total (X := A) (Y := B)) x
  have h' : (biprod.inl : A ⟶ A ⊞ B) ((biprod.fst : A ⊞ B ⟶ A) x) +
      (biprod.inr : B ⟶ A ⊞ B) ((biprod.snd : A ⊞ B ⟶ B) x) = x := h
  rw [h₁, h₂, map_zero, map_zero, add_zero] at h'
  exact h'.symm

/-- Let `X = U ∪ V` with open subsets and `Hₙ₊₁(X; ℤ) = 0`. A class of `U ∩ V` is zero if it
vanishes in `U` and in `V`. -/
theorem eq_zero_of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {n : ℕ}
    (hX : Subsingleton (AbsHomology X (n + 1))) (z : AbsHomology (U ∩ V : Set X) n)
    (h₁ : homMap (ContinuousMap.inclusion inter_subset_left) n z = 0)
    (h₂ : homMap (ContinuousMap.inclusion inter_subset_right) n z = 0) : z = 0 := by
  have h := TopCat.mayerVietoris_exact₁ (X := TopCat.of X) intObj hU hV hUV (n + 1) n
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 h z (by
    have k1 := ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_fst intObj
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s := U)
        (t := V))))) (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (inter_subset_right (s := U) (t := V))))) n) z
    have k2 := ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_snd intObj
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s := U)
        (t := V))))) (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (inter_subset_right (s := U) (t := V))))) n) z
    exact biprod_apply_eq_zero _ (k1.trans h₁) (k2.trans (neg_eq_zero.2 h₂)))
  have h0 : y = 0 := Subsingleton.elim (α := AbsHomology X (n + 1)) _ _
  rw [h0, map_zero] at hy
  exact hy.symm

end Cover

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [T2Space X] {i l : ℕ}
  {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X} (h : IsSphereTube (E := E) φ)

/-- The map `(x, y) ↦ φ(x, y)` of `Sⁱ × Sˡ` to the complement of the core. -/
def link : C(UnitSphere i × UnitSphere l, h.compl) :=
  ⟨fun p ↦ ⟨φ (p.1, p.2), h.apply_mem_compl.2 (ne_zero_of_mem_unit_sphere p.2)⟩,
    (h.continuous.comp (by fun_prop)).subtype_mk _⟩

theorem compl_union_range : (h.compl : Set X) ∪ range φ = univ := eq_univ_of_forall fun x ↦ by
  by_cases hx : x ∈ range φ
  · exact .inr hx
  · exact .inl (h.mem_compl_of_notMem_range hx)

/-- The tube without its core is `Sⁱ × (ℝˡ⁺¹ ∖ 0)`. -/
def tubeCoord (z : ((h.compl : Set X) ∩ range φ : Set X)) :
    UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) :=
  h.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨z, z.2.2⟩

theorem continuous_tubeCoord : Continuous (tubeCoord h) :=
  h.isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp (by fun_prop)

theorem apply_tubeCoord (z : ((h.compl : Set X) ∩ range φ : Set X)) : φ (tubeCoord h z) = z :=
  congrArg Subtype.val (h.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply ⟨z, z.2.2⟩)

theorem tubeCoord_snd_ne (z : ((h.compl : Set X) ∩ range φ : Set X)) : (tubeCoord h z).2 ≠ 0 :=
  h.apply_mem_compl.1 ((apply_tubeCoord h z).symm ▸ z.2.1)

/-- The retraction of the tube without its core to `Sⁱ × Sˡ`. -/
def tubeRetraction : C(((h.compl : Set X) ∩ range φ : Set X), UnitSphere i × UnitSphere l) where
  toFun z := ((tubeCoord h z).1, ⟨‖(tubeCoord h z).2‖⁻¹ • (tubeCoord h z).2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (tubeCoord_snd_ne h z))]⟩)
  continuous_toFun := by
    have h1 := continuous_tubeCoord h
    refine h1.fst.prodMk (Continuous.subtype_mk ?_ _)
    exact (h1.snd.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (tubeCoord_snd_ne h z)).smul h1.snd

theorem homotopic_link_tubeRetraction :
    ((link h).comp (tubeRetraction h)).Homotopic (ContinuousMap.inclusion inter_subset_left) := by
  have h0 (t : unitInterval) (z) : (1 - (t : ℝ)) * ‖(tubeCoord h z).2‖⁻¹ + t ≠ 0 := by
    have h1 := inv_pos.2 (norm_pos_iff.2 (tubeCoord_snd_ne h z))
    rcases eq_or_lt_of_le t.2.1 with h2 | h2
    · rw [← h2]; simpa using tubeCoord_snd_ne h z
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h1.le) h2).ne'
  have h1 := continuous_tubeCoord h
  refine ⟨{
    toFun := fun p ↦ ⟨φ ((tubeCoord h p.2).1,
      ((1 - (p.1 : ℝ)) * ‖(tubeCoord h p.2).2‖⁻¹ + p.1) • (tubeCoord h p.2).2),
        h.apply_mem_compl.2 (smul_ne_zero (h0 _ _) (tubeCoord_snd_ne h _))⟩
    continuous_toFun := (h.continuous.comp (by
      have h2 : Continuous fun p : unitInterval × ((h.compl : Set X) ∩ range φ : Set X) ↦
          ‖(tubeCoord h p.2).2‖⁻¹ := (h1.snd.norm.inv₀ fun z ↦
        norm_ne_zero_iff.2 (tubeCoord_snd_ne h z)).comp continuous_snd
      fun_prop)).subtype_mk _
    map_zero_left := fun z ↦ Subtype.ext ?_
    map_one_left := fun z ↦ Subtype.ext ?_ }⟩
  · change φ (_, ((1 - (0 : ℝ)) * _ + 0) • _) = φ (_, _ • _)
    rw [sub_zero, one_mul, add_zero]
    rfl
  · change φ (_, ((1 - (1 : ℝ)) * _ + 1) • _) = _
    rw [sub_self, zero_mul, zero_add, one_smul]
    exact apply_tubeCoord h z

/-- **Classes of the complement that vanish in** `X` come from `Sⁱ × Sˡ`. -/
theorem exists_homMap_link {n : ℕ} (v : AbsHomology h.compl n) (hv : homMap h.val n v = 0) :
    ∃ y, homMap (link h) n y = v := by
  obtain ⟨z, hz⟩ := exists_inter_of_eq_zero h.compl.isOpen h.isOpenEmbedding.isOpen_range
    (compl_union_range h) (n := n) v hv
  refine ⟨homMap (tubeRetraction h) n z, ?_⟩
  rw [← homMap_comp, homMap_eq_of_homotopic (homotopic_link_tubeRetraction h)]
  exact hz

/-- **Injectivity.** If `Hₙ₊₁(X; ℤ) = 0`, a class of `Sⁱ × Sˡ` is zero if it vanishes in the
complement of the core and in `Sⁱ`. -/
theorem eq_zero_of_homMap_link {n : ℕ} (hX : Subsingleton (AbsHomology X (n + 1)))
    (y : AbsHomology (UnitSphere i × UnitSphere l) n) (h₁ : homMap (link h) n y = 0)
    (h₂ : homMap ContinuousMap.fst n y = 0) : y = 0 := by
  let j : C(UnitSphere i × UnitSphere l, ((h.compl : Set X) ∩ range φ : Set X)) :=
    ⟨fun p ↦ ⟨link h p, (link h p).2, _, rfl⟩, by fun_prop⟩
  have hj : (tubeRetraction h).comp j = .id _ := by
    refine ContinuousMap.ext fun p ↦ ?_
    have h1 : tubeCoord h (j p) = (p.1, (p.2 : EuclideanSpace ℝ (Fin (l + 1)))) :=
      h.isOpenEmbedding.injective (apply_tubeCoord h (j p))
    have h2 : ‖(p.2 : EuclideanSpace ℝ (Fin (l + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
    refine Prod.ext (show (tubeCoord h (j p)).1 = p.1 from congrArg Prod.fst h1) (Subtype.ext ?_)
    change ‖(tubeCoord h (j p)).2‖⁻¹ • (tubeCoord h (j p)).2 = _
    rw [h1, h2, inv_one, one_smul]
    rfl
  let r : C(UnitSphere i, range φ) :=
    ⟨fun x ↦ ⟨φ (x, 0), _, rfl⟩, (h.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hr : ((ContinuousMap.inclusion inter_subset_right).comp j).Homotopic
      (r.comp ContinuousMap.fst) :=
    ⟨{ toFun := fun p ↦ ⟨φ (p.2.1, (1 - (p.1 : ℝ)) • (p.2.2 : EuclideanSpace ℝ _)), _, rfl⟩
       continuous_toFun := (h.continuous.comp (by fun_prop)).subtype_mk _
       map_zero_left := fun x ↦ Subtype.ext (by
        change φ (_, (1 - (0 : ℝ)) • _) = φ _
        rw [sub_zero, one_smul])
       map_one_left := fun x ↦ Subtype.ext (by
        change φ (_, (1 - (1 : ℝ)) • _) = φ _
        rw [sub_self, zero_smul]
        rfl) }⟩
  have h3 := eq_zero_of_cover h.compl.isOpen h.isOpenEmbedding.isOpen_range (compl_union_range h)
    hX (homMap j n y) ((homMap_comp _ _ _ _).symm.trans h₁) (by
      rw [← homMap_comp, homMap_eq_of_homotopic hr, homMap_comp, h₂, map_zero])
  rw [← homMap_id n y, ← hj, homMap_comp, h3, map_zero]

end TopComb.MiddleDimension
