module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TopComb.EquivariantHopf.SuspendedPairs.SuspensionComplex
public import TopComb.LensSpace.MapDegree

/-!
# The fixed sets of `Σⁿ(σX)` for groups without fixed points in `X`

T. tom Dieck, *Transformation Groups*, p. 129. Let `X` be a `G`-space and `H` a subgroup of `G` with
`X^H = ∅`. Then `(Σⁿ(σX))^H` is homeomorphic to the sphere `Sⁿ`
(`TopComb.nonempty_homeomorph_iteratedSuspension`); in the book this is stated for `H = G`. The
topology of `X` is arbitrary.

The proof has two parts. The iterated suspension of the empty space is the one-point
compactification of `ℝⁿ` (`TopComb.exists_onePoint_iteratedSuspension`). The inclusion `∅ → X`
induces a continuous bijection of its suspension with `(Σⁿ(σX))^H`; its inverse is continuous, since
the map to the suspension of a point shows that `(Σⁿ(σX))^H` is a Hausdorff space.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint Module Metric

namespace TopComb

variable {G : Type} [Group G]

namespace GSuspension

variable {A : Type} [TopologicalSpace A] [MulAction G A] {a₀ : A} (ha : ∀ g : G, g • a₀ = a₀)

/-- The suspension of the one-point compactification of `E` is the one-point compactification of
`ℝ × E`. -/
theorem exists_onePoint {E : Type} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    (e : OnePoint E ≃ₜ A) (he : e ∞ = a₀) :
    ∃ e' : OnePoint (ℝ × E) ≃ₜ GSuspension ha, e' ∞ = pt ha := by
  have : CompactSpace A := e.compactSpace
  have : T2Space A := e.t2Space
  have : CompactSpace (GSuspension ha) := by
    refine ⟨?_⟩
    have h : range (fun p : I × A ↦ q ha p.1 p.2) = univ := eq_univ_of_forall fun z ↦ by
      obtain ⟨t, a, h⟩ := exists_q ha z
      exact ⟨(t, a), h⟩
    rw [← h]
    exact isCompact_range (continuous_q ha)
  let f : ℝ × E → GSuspension ha := fun p ↦ q ha (unitInterval.sigmoid p.1) (e (p.2 : OnePoint E))
  have hf0 (p : ℝ × E) : f p ≠ pt ha := fun h ↦ by
    rcases (q_eq_pt_iff ha).1 h with (h | h) | h
    · exact (unitInterval.sigmoid_pos p.1).ne' h
    · exact (unitInterval.sigmoid_lt_one p.1).ne h
    · exact OnePoint.coe_ne_infty p.2 (e.injective (h.trans he.symm))
  have hj : IsOpenEmbedding fun p : ℝ × E ↦ (unitInterval.sigmoid p.1, e (p.2 : OnePoint E)) :=
    IsOpenEmbedding.prodMap
      ⟨isEmbedding_sigmoid, unitInterval.range_sigmoid ▸ isOpen_Ioo⟩
      (e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ((continuous_q ha).comp hj.continuous)
      (fun p p' h ↦ hj.injective (q_injOn ha h (hf0 p))) fun U hU ↦ ?_
    convert isOpen_image_q ha (hj.isOpenMap U hU) ?_ using 1
    · ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ p' h
      exact q_injOn ha h (hf0 p) ▸ ⟨p, hp, rfl⟩
  refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq (pt ha) f hf.isEmbedding ?_, rfl⟩
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    exact hf0 p
  · obtain ⟨t, a, rfl⟩ := exists_q ha z
    have h := (q_eq_pt_iff ha).not.1 hz
    rw [not_or, not_or] at h
    obtain ⟨a, rfl⟩ := e.surjective a
    induction a using OnePoint.rec with
    | infty => exact absurd he h.2
    | coe a =>
      obtain ⟨s, rfl⟩ : t ∈ range unitInterval.sigmoid := by
        rw [unitInterval.range_sigmoid]
        exact ⟨unitInterval.pos_iff_ne_zero.2 h.1.1, unitInterval.lt_one_iff_ne_one.2 h.1.2⟩
      exact ⟨(s, a), rfl⟩

end GSuspension

section Empty

variable [TopologicalSpace G] [LocallyCompactSpace G] (X : Type) [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **The iterated suspension of the empty space** is the one-point compactification of `ℝⁿ`. -/
theorem exists_onePoint_iteratedSuspension [IsEmpty X] : ∀ n,
    ∃ e : OnePoint (Fin n → ℝ) ≃ₜ (iteratedSuspension G X n).carrier,
      e ∞ = (iteratedSuspension G X n).base
  | 0 => by
    have hp (z : GUSuspension X) : ∃ b, GUSuspension.pole X b = z := by
      rcases GUSuspension.mk_or_pole z with ⟨_, x, _⟩ | h
      · exact isEmptyElim x
      · exact h
    have : Finite (GUSuspension X) := Finite.of_surjective _ hp
    have h10 : GUSuspension.pole X true ≠ GUSuspension.pole X false := fun h ↦
      one_ne_zero (congrArg GUSuspension.height h)
    refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq (Y := GUSuspension X) (GUSuspension.pole X false)
      (fun _ ↦ GUSuspension.pole X true) (.of_subsingleton _) ?_, rfl⟩
    ext z
    obtain ⟨b, rfl⟩ := hp z
    cases b
    · exact ⟨fun ⟨_, h⟩ ↦ absurd h h10, fun h ↦ absurd rfl h⟩
    · exact ⟨fun _ ↦ h10, fun _ ↦ ⟨0, rfl⟩⟩
  | n + 1 => by
    obtain ⟨e, he⟩ := exists_onePoint_iteratedSuspension n
    obtain ⟨e', he'⟩ := GSuspension.exists_onePoint (iteratedSuspension G X n).smul_base e he
    let c : (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × (Fin n → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
    exact ⟨c.toHomeomorph.onePointCongr.trans e', he'⟩

variable {X} {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- Suspension is compatible with composition. -/
theorem iteratedSuspensionMap_comp_apply {T : Type} [TopologicalSpace T] [MulAction G T]
    [ContinuousSMul G T] (g : GMap G Y T) (f : GMap G X Y) : ∀ n z,
    (iteratedSuspensionMap (g.comp f) n).1 z =
      (iteratedSuspensionMap g n).1 ((iteratedSuspensionMap f n).1 z)
  | 0, z => by
    rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl
  | n + 1, z => by
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q (iteratedSuspension G X n).smul_base z
    exact congrArg (GSuspension.q (iteratedSuspension G T n).smul_base t)
      (iteratedSuspensionMap_comp_apply g f n a)

/-- The suspension of an injective map is injective. -/
theorem injective_iteratedSuspensionMap {f : GMap G X Y} (hf : Function.Injective f.1) : ∀ n,
    Function.Injective (iteratedSuspensionMap f n).1
  | 0 => fun z w h ↦ by
    have hz := (GUSuspension.height_map f z).symm.trans
      ((congrArg GUSuspension.height h).trans (GUSuspension.height_map f w))
    by_cases h0 : GUSuspension.height z = 0
    · exact (GUSuspension.height_eq_zero_iff.1 h0).trans
        (GUSuspension.height_eq_zero_iff.1 (hz.symm.trans h0)).symm
    by_cases h1 : GUSuspension.height z = 1
    · exact (GUSuspension.height_eq_one_iff.1 h1).trans
        (GUSuspension.height_eq_one_iff.1 (hz.symm.trans h1)).symm
    rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · rcases GUSuspension.mk_or_pole w with ⟨t', x', rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨h2, h3⟩ := (GUSuspension.mk_eq_mk_iff h0 h1).1 h
        exact congrArg₂ GUSuspension.mk h2 (hf h3)
      · cases b
        · exact absurd hz h0
        · exact absurd hz h1
    · cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
  | n + 1 => fun z w h ↦ by
    have ih := injective_iteratedSuspensionMap hf n
    have hb : (iteratedSuspensionMap f n).1 (iteratedSuspension G X n).base =
        (iteratedSuspension G Y n).base := (iteratedSuspensionMap f n).2.2
    have h0 (z : (iteratedSuspension G X (n + 1)).carrier)
        (h : (iteratedSuspensionMap f (n + 1)).1 z = (iteratedSuspension G Y (n + 1)).base) :
        z = (iteratedSuspension G X (n + 1)).base := by
      obtain ⟨t, a, rfl⟩ := GSuspension.exists_q (iteratedSuspension G X n).smul_base z
      refine (GSuspension.q_eq_pt_iff _).2 (((GSuspension.q_eq_pt_iff _).1 h).imp id fun h ↦ ?_)
      exact ih (h.trans hb.symm)
    by_cases hz : (iteratedSuspensionMap f (n + 1)).1 z = (iteratedSuspension G Y (n + 1)).base
    · exact (h0 z hz).trans (h0 w (h.symm.trans hz)).symm
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q (iteratedSuspension G X n).smul_base z
    obtain ⟨t', a', rfl⟩ := GSuspension.exists_q (iteratedSuspension G X n).smul_base w
    have h1 := GSuspension.q_injOn (iteratedSuspension G Y n).smul_base
      (p := (t, (iteratedSuspensionMap f n).1 a))
      (p' := (t', (iteratedSuspensionMap f n).1 a')) h hz
    rw [Prod.mk.injEq] at h1
    rw [h1.1, ih h1.2]

/-- If `Y^H` is empty, the points of `(Σⁿ(σY))^H` come from the suspension of the empty space. -/
theorem exists_of_mem_fixedPoints {H : Subgroup G} (hY : IsEmpty (MulAction.fixedPoints H Y))
    (f : GMap G X Y) : ∀ n, ∀ z ∈ MulAction.fixedPoints H (iteratedSuspension G Y n).carrier,
      ∃ w, (iteratedSuspensionMap f n).1 w = z
  | 0, z, hz => by
    rcases GUSuspension.mk_or_pole z with ⟨t, y, rfl⟩ | ⟨b, rfl⟩
    · by_cases h0 : t = 0
      · exact ⟨GUSuspension.pole X false, by rw [h0, GUSuspension.mk_zero]; rfl⟩
      by_cases h1 : t = 1
      · exact ⟨GUSuspension.pole X true, by rw [h1, GUSuspension.mk_one]; rfl⟩
      · exact (hY.false ⟨y, fun g ↦ ((GUSuspension.mk_eq_mk_iff h0 h1).1 (hz g).symm).2.symm⟩).elim
    · exact ⟨GUSuspension.pole X b, rfl⟩
  | n + 1, z, hz => by
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q (iteratedSuspension G Y n).smul_base z
    by_cases h : GSuspension.q (iteratedSuspension G Y n).smul_base t a =
        GSuspension.pt (iteratedSuspension G Y n).smul_base
    · exact ⟨GSuspension.pt (iteratedSuspension G X n).smul_base, h.symm⟩
    · obtain ⟨b, hb⟩ := exists_of_mem_fixedPoints hY f n a fun g ↦
        (congrArg Prod.snd (GSuspension.q_injOn _ (p := (t, a)) (p' := (t, (g : G) • a))
          (hz g).symm h)).symm
      exact ⟨GSuspension.q (iteratedSuspension G X n).smul_base t b,
        congrArg (GSuspension.q (iteratedSuspension G Y n).smul_base t) hb⟩

/-- **The fixed sets of `Σⁿ(σX)` for a group `H` without fixed points in `X`** (tom Dieck, p. 129):
`(Σⁿ(σX))^H` is homeomorphic to the one-point compactification of `ℝⁿ`. -/
theorem nonempty_onePoint_homeomorph {H : Subgroup G} (hX : IsEmpty (MulAction.fixedPoints H X))
    (n : ℕ) : Nonempty (OnePoint (Fin n → ℝ) ≃ₜ
      MulAction.fixedPoints H (iteratedSuspension G X n).carrier) := by
  let E : SubMulAction G X := ⊥
  have hE : IsEmpty E := inferInstanceAs (IsEmpty (∅ : Set X))
  let i : GMap G E X := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩
  let c : GMap G X PUnit := ⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩, fun _ _ ↦ rfl⟩
  let F := iteratedSuspensionMap i n
  let C := iteratedSuspensionMap c n
  obtain ⟨e, -⟩ := exists_onePoint_iteratedSuspension (G := G) E n
  have : CompactSpace (iteratedSuspension G E n).carrier := e.compactSpace
  have hCF : Function.Injective (C.1 ∘ F.1) := by
    have h1 : C.1 ∘ F.1 = (iteratedSuspensionMap (c.comp i) n).1 :=
      funext fun z ↦ (iteratedSuspensionMap_comp_apply c i n z).symm
    rw [h1]
    exact injective_iteratedSuspensionMap (fun x ↦ isEmptyElim x) n
  have hm (w : (iteratedSuspension G E n).carrier) :
      F.1 w ∈ MulAction.fixedPoints H (iteratedSuspension G X n).carrier := fun g ↦ by
    refine (F.2.1 (g : G) w).symm.trans (congrArg F.1 ?_)
    have h1 : MulAction.stabilizer G w ∈ insert ⊤ (isotropyTypes G E) :=
      isotropyTypes_iteratedSuspension G E n ▸ ⟨w, rfl⟩
    rcases h1 with h1 | ⟨x, -⟩
    · exact h1.ge (Subgroup.mem_top (g : G))
    · exact isEmptyElim x
  let j : C((iteratedSuspension G E n).carrier,
      MulAction.fixedPoints H (iteratedSuspension G X n).carrier) :=
    ⟨fun w ↦ ⟨F.1 w, hm w⟩, F.1.continuous.subtype_mk _⟩
  have hj : Function.Bijective j := by
    refine ⟨fun w w' h ↦ hCF (congrArg (fun z ↦ C.1 z.1) h), fun z ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_of_mem_fixedPoints hX i n z.1 z.2
    exact ⟨w, Subtype.ext hw⟩
  have := t2Space_iteratedSuspension G PUnit n
  have : T2Space (MulAction.fixedPoints H (iteratedSuspension G X n).carrier) := by
    refine .of_injective_continuous (f := fun z ↦ C.1 z.1) (fun z z' h ↦ ?_)
      (C.1.continuous.comp continuous_subtype_val)
    obtain ⟨w, rfl⟩ := hj.2 z
    obtain ⟨w', rfl⟩ := hj.2 z'
    exact congrArg j (hCF h)
  exact ⟨e.trans (Continuous.homeoOfEquivCompactToT2 (f := .ofBijective j hj) j.continuous)⟩

/-- **The fixed sets of `Σⁿ(σX)` for a group `H` without fixed points in `X`** (tom Dieck, p. 129):
if `X^H = ∅`, then `(Σⁿ(σX))^H` is homeomorphic to the sphere `Sⁿ`. -/
theorem nonempty_homeomorph_iteratedSuspension {H : Subgroup G}
    (hX : IsEmpty (MulAction.fixedPoints H X)) (n : ℕ) :
    Nonempty (MulAction.fixedPoints H (iteratedSuspension G X n).carrier ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨e⟩ := nonempty_onePoint_homeomorph hX n
  exact ⟨e.symm.trans (onePointEquivSphereOfFinrankEq (by simp))⟩

/-- If `X^H = ∅`, then `Hⁿ((Σⁿ(σX))^H; ℤ) ≅ ℤ`, `n ≥ 2`. -/
theorem nonempty_orientation_of_isEmpty {H : Subgroup G}
    (hX : IsEmpty (MulAction.fixedPoints H X)) (n : ℕ) :
    Nonempty (CohomologyOrientation
      (MulAction.fixedPoints H (iteratedSuspension G X (n + 2)).carrier) (n + 2)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_iteratedSuspension hX (n + 2)
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (n := n)
    (V := EuclideanSpace ℝ (Fin (n + 2 + 1))) (by simp)
  exact ⟨o.congr e.symm⟩

/-- If `X^H = ∅`, then `π_n((Σⁿ(σX))^H) ≅ ℤ`, `n ≥ 2`. -/
theorem nonempty_homotopyEquiv_of_isEmpty {H : Subgroup G}
    (hX : IsEmpty (MulAction.fixedPoints H X)) (n : ℕ)
    (y : MulAction.fixedPoints H (iteratedSuspension G X (n + 2)).carrier) :
    Nonempty (HomotopyGroup (Fin (n + 2))
      (MulAction.fixedPoints H (iteratedSuspension G X (n + 2)).carrier) y ≃*
        Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_iteratedSuspension hX (n + 2)
  obtain ⟨i⟩ := nonempty_sphere_homotopyGroup_mulEquiv (n := n)
    (V := EuclideanSpace ℝ (Fin (n + 2 + 1))) (by simp) (e y)
  exact ⟨(HomotopyGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv y).trans i⟩

end Empty

end TopComb
