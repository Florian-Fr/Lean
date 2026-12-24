module

public import TopComb.EquivariantHomotopy.TorusRep.CharacterKernels
public import TopComb.EquivariantHomotopy.TorusRep.LinearModel
public import TopComb.EquivariantHomotopy.TorusRep.RationalSpheres
public import TopComb.EquivariantHomotopy.TorusRep.Classification
public import TopComb.Cech.TorusDensity
public import TopComb.Cech.TorusDimensionCompact
public import TopComb.LieGroups.Finiteness.QuotientLieGroup

/-!
# Dimension functions for a torus are stably linear

Let `X` be a compact Hausdorff space with an action of a torus `T`, with finitely many isotropy
groups, such that the fixed sets of all closed subgroups are homotopy spheres. Then the dimension
function of `X` is that of a virtual representation: there are nontrivial characters such that
`d(L) + 2 |{i | L ≤ ker χ'_i}| = d(T) + 2 |{i | L ≤ ker χ_i}|` for all closed subgroups `L`
(T. tom Dieck, *Transformation Groups*, III (5.16), part (ii) of the proof).

Borel's formula for the torus `T/L` on `X^L` expresses `d(L)` by the numbers `d(S)` for the kernels
`S` of characters with `S/L` connected. Hence it suffices to find characters for which the equation
holds at all kernels, and this is a finite triangular system.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open TopComb.BorelFormula TopComb.Cech TopComb.HomotopySphere TopComb.HomotopyRep

namespace TopComb.TorusRep

universe u

section Coordinates

variable {T X : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] {L : Subgroup T} {k : ℕ}

/-- The action of `T/L`, in coordinates, on the fixed set of `L`. -/
abbrev coordinateAction (e : T ⧸ L ≃ₜ* (Fin k → Circle)) :
    MulAction (Fin k → Circle) (fixedPoints L X) :=
  MulAction.compHom _ e.symm.toMulEquiv.toMonoidHom

omit [IsTopologicalGroup T] [TopologicalSpace X] [ContinuousSMul T X] in
theorem coordinateAction_smul (e : T ⧸ L ≃ₜ* (Fin k → Circle)) (g : T) (x : fixedPoints L X) :
    letI := coordinateAction (X := X) e
    ((e (QuotientGroup.mk g) • x : fixedPoints L X) : X) = g • (x : X) := by
  change ((e.symm (e (QuotientGroup.mk g)) • x : fixedPoints L X) : X) = _
  rw [e.symm_apply_apply]
  rfl

theorem continuousSMul_coordinate (e : T ⧸ L ≃ₜ* (Fin k → Circle)) :
    letI := coordinateAction (X := X) e
    ContinuousSMul (Fin k → Circle) (fixedPoints L X) := by
  let _ := coordinateAction (X := X) e
  have h : Continuous fun p : (T ⧸ L) × fixedPoints L X => p.1 • p.2 := by
    have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk (s := L)) (id : fixedPoints L X → _)) :=
      QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    rw [← hq.isQuotientMap.continuous_iff.symm]
    exact (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact ⟨h.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩

/-- The character of `T` which defines a subtorus of codimension one in the coordinates of
`T/L`. -/
def coordinateChar (e : T ⧸ L ≃ₜ* (Fin k → Circle)) (H : Subtorus k) : T →ₜ* Circle where
  toMonoidHom := (torusChar (weight H)).comp (e.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' L))
  continuous_toFun := (continuous_torusChar _).comp (e.continuous.comp continuous_quotient_mk')

omit [IsTopologicalGroup T] in
theorem coordinateChar_surjective (e : T ⧸ L ≃ₜ* (Fin k → Circle)) (H : Subtorus k) :
    Function.Surjective (coordinateChar e H) :=
  (torusChar_surjective (ne_zero_of_gcd_eq_one (weight_primitive H))).comp
    (e.surjective.comp (QuotientGroup.mk'_surjective L))

omit [IsTopologicalGroup T] in
theorem mem_ker_coordinateChar (e : T ⧸ L ≃ₜ* (Fin k → Circle)) (H : Subtorus k) (g : T) :
    g ∈ (coordinateChar e H).toMonoidHom.ker ↔ e (QuotientGroup.mk g) ∈ H.val := by
  rw [← weight_ker H]
  exact Iff.rfl

/-- The fixed sets of subgroups of the coordinate torus are fixed sets in `X`. -/
def coordinateFixed (e : T ⧸ L ≃ₜ* (Fin k → Circle)) (B : Subgroup (Fin k → Circle))
    (S : Subgroup T) (hS : ∀ g, g ∈ S ↔ e (QuotientGroup.mk g) ∈ B) :
    letI := coordinateAction (X := X) e
    fixedPoints B (fixedPoints L X) ≃ₜ fixedPoints S X :=
  letI := coordinateAction (X := X) e
  { toFun := fun x => ⟨x.1.1, fun g => by
      have h := congrArg Subtype.val (x.2 ⟨_, (hS g.1).mp g.2⟩)
      exact (coordinateAction_smul e g.1 x.1).symm.trans h⟩
    invFun := fun x => ⟨⟨x.1, fun g => x.2 ⟨g.1, (hS g.1).mpr (by
        rw [(QuotientGroup.eq_one_iff g.1).mpr g.2, map_one]; exact B.one_mem)⟩⟩, fun b => by
      obtain ⟨q, hq⟩ := e.surjective b.1
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine Subtype.ext ?_
      change ((b.1 • _ : fixedPoints L X) : X) = _
      rw [← hq, coordinateAction_smul]
      exact x.2 ⟨g, (hS g).mpr (hq ▸ b.2)⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

end Coordinates

section Borel

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]

omit [CompactSpace T] [ConnectedSpace T] in
/-- The shifted dimension of a compact homotopy sphere. -/
theorem shiftedSphere_eq {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {n r : ℕ}
    (h : HasIndex Y n) (hr : ShiftedSphere Y r) : n = r := by
  rcases n with _ | n
  · exact ShiftedSphere.eq (.inl ⟨rfl, h.zero_iff.mp rfl⟩) hr
  · exact ShiftedSphere.eq (.inr ⟨n, rfl, isRatCohomologySphere_of_hasIndex h⟩) hr

/-- **Borel's formula for homotopy spheres.** For a closed subgroup `L` of the torus `T` there is a
family of characters onto the circle, trivial on `L`, such that for all actions on compact spaces
with finitely many isotropy groups and homotopy spheres as fixed sets the number `d(L)` is
determined by the values of `d` at `T` and at the kernels of these characters. -/
theorem exists_multiplicities (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) {L : Subgroup T}
    (hL : IsClosed (L : Set T)) :
    ∃ (k : ℕ) (c : Subtorus k → T →ₜ* Circle), (∀ H, Function.Surjective (c H)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] [T2Space X]
        [CompactSpace X] (d : Subgroup T → ℕ) (_ : (range fun x : X => stabilizer T x).Finite)
        (_ : HasDimensions X d), ∃ m : Subtorus k →₀ ℕ,
          (∀ H, d (c H).toMonoidHom.ker = d ⊤ + 2 * m H) ∧
            d L = d ⊤ + m.sum fun _ a => 2 * a := by
  have := hT.isTopologicalGroup
  have : CompactSpace (T ⧸ L) := Quotient.compactSpace
  have : ConnectedSpace (T ⧸ L) :=
    (QuotientGroup.mk_surjective (s := L)).connectedSpace continuous_quotient_mk'
  have hQ := isFiniteDimRealLieGroup_quotient hT hL
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hQ
  refine ⟨k, coordinateChar e, coordinateChar_surjective e, fun X => ?_⟩
  intro _ _ _ _ _ d hfin hd
  let _ := coordinateAction (X := X) e
  have := continuousSMul_coordinate (X := X) e
  have hcl (S : Subgroup T) : IsClosed (fixedPoints S X) := by
    have h : fixedPoints S X = ⋂ g : S, {x | g.1 • x = x} := by ext; simp
    rw [h]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g.1) continuous_id
  have hc (S : Subgroup T) : CompactSpace (fixedPoints S X) :=
    isCompact_iff_compactSpace.mp (hcl S).isCompact
  have hker (H : Subtorus k) : IsClosed ((coordinateChar e H).toMonoidHom.ker : Set T) :=
    isClosed_singleton.preimage (coordinateChar e H).continuous
  let φ (H : Subtorus k) := coordinateFixed (X := X) e H.val _ (mem_ker_coordinateChar e H)
  have htop : Nonempty (fixedPoints (Fin k → Circle) (fixedPoints L X) ≃ₜ
      fixedPoints (⊤ : Subgroup T) X) :=
    ⟨(Homeomorph.setCongr (show fixedPoints (Fin k → Circle) (fixedPoints L X) =
        fixedPoints (⊤ : Subgroup (Fin k → Circle)) (fixedPoints L X) from
          Set.ext fun x => ⟨fun h g => h g.1, fun h g => h ⟨g, trivial⟩⟩)).trans
      (coordinateFixed (X := X) e ⊤ ⊤ fun g => iff_of_true trivial trivial)⟩
  obtain ⟨φ₀⟩ := htop
  rcases Nat.eq_zero_or_eq_succ_pred (d L) with h0 | h0
  · have he : IsEmpty (fixedPoints L X) := (hd L hL).zero_iff.mp h0
    have h1 : d ⊤ = 0 := (hd ⊤ isClosed_univ).zero_iff.mpr
      ⟨fun x => he.false ⟨x.1, fun g => x.2 ⟨g.1, trivial⟩⟩⟩
    refine ⟨0, fun H => ?_, by rw [h0, h1, Finsupp.sum_zero_index, add_zero]⟩
    rw [h1]
    exact (hd _ (hker H)).zero_iff.mpr ⟨fun x => he.false ((φ H).symm x).1⟩
  have hS := isRatCohomologySphere_of_hasIndex (h0 ▸ hd L hL)
  have hf : (range fun x : fixedPoints L X => stabilizer (Fin k → Circle) x).Finite := by
    refine (hfin.image fun S =>
      (S.map (QuotientGroup.mk' L)).map e.toMulEquiv.toMonoidHom).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨x.1, rfl⟩, ?_⟩
    ext b
    obtain ⟨q, rfl⟩ := e.surjective b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · rintro ⟨_, ⟨g', hg', rfl⟩, h⟩
      have h' : e (QuotientGroup.mk g) = e (QuotientGroup.mk g') := h.symm
      rw [h']
      exact Subtype.ext ((coordinateAction_smul e g' x).trans hg')
    · intro h
      refine ⟨_, ⟨g, ?_, rfl⟩, rfl⟩
      exact (coordinateAction_smul e g x).symm.trans (congrArg Subtype.val h)
  obtain ⟨r, m, h⟩ := TorusDimension.exists_table (fun _ _ _ => finitistic_of_compactSpace) hf hS
  have hr : d ⊤ = r := by
    have : CompactSpace (fixedPoints (Fin k → Circle) (fixedPoints L X)) :=
      φ₀.symm.compactSpace
    refine shiftedSphere_eq ?_ h.stationary
    obtain ⟨a⟩ := hd ⊤ isClosed_univ
    exact ⟨φ₀.toHomotopyEquiv.trans a⟩
  refine ⟨m, fun H => ?_, ?_⟩
  · have : CompactSpace (fixedPoints H.val (fixedPoints L X)) := (φ H).symm.compactSpace
    rw [hr]
    refine shiftedSphere_eq ?_ (h.piece H)
    obtain ⟨a⟩ := hd _ (hker H)
    exact ⟨(φ H).toHomotopyEquiv.trans a⟩
  · rw [hr, h0]
    exact h.sum

end Borel

section Characters

variable {T : Type u} [CommGroup T] [TopologicalSpace T]

open scoped Classical in
/-- Families of characters with prescribed multiplicities. -/
theorem exists_family (D : Finset (Subgroup T)) (ψ : Subgroup T → T →ₜ* Circle)
    (hψ : ∀ S ∈ D, Function.Surjective (ψ S) ∧ S = (ψ S).toMonoidHom.ker) (a : Subgroup T → ℕ) :
    ∃ (m : ℕ) (χ : Fin m → T →ₜ* Circle), (∀ i, Function.Surjective (χ i)) ∧
      ∀ L, count χ L = ∑ S ∈ D with L ≤ S, a S := by
  let I := Σ S : D, Fin (a S.1)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => ψ (e i).1.1, fun i => (hψ _ (e i).1.2).1, fun L => ?_⟩
  rw [count, Finset.sum_filter, ← Finset.sum_coe_sort D]
  refine (e.sum_comp fun x : I => if L ≤ (ψ x.1.1).toMonoidHom.ker then 1 else 0).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine (Finset.sum_const (s := (Finset.univ : Finset (Fin (a S.1))))
    (if L ≤ (ψ S.1).toMonoidHom.ker then 1 else 0)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, ← (hψ S.1 S.2).2, smul_eq_mul]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

/-- The unit sphere of a sum of characters has finitely many isotropy groups. -/
theorem finite_stabilizers_repSphere {m : ℕ} (χ : Fin m → T →ₜ* Circle) :
    (range fun x : RepSphere (charRep.{u} χ) => stabilizer T x).Finite := by
  classical
  refine (finite_range fun J : Finset (ULift.{u} (Fin m)) =>
    ⨅ i ∈ J, (χ i.down).toMonoidHom.ker).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨Finset.univ.filter fun i => x.1 i ≠ 0, Subgroup.ext fun g => ?_⟩
  simp only [Subgroup.mem_iInf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine Subtype.ext (PiLp.ext fun i => ?_)
    change (χ i.down g : ℂ) * x.1 i = x.1 i
    by_cases hi : x.1 i = 0
    · rw [hi, mul_zero]
    · rw [show χ i.down g = 1 from h i hi, Circle.coe_one, one_mul]
  · intro h i hi
    have h1 : (χ i.down g : ℂ) * x.1 i = x.1 i :=
      congrArg (fun v : CharSpace.{u} m => v i) (congrArg Subtype.val h)
    exact Circle.ext (mul_right_cancel₀ hi (h1.trans (one_mul _).symm))

variable [CompactSpace T] [ConnectedSpace T] {X : Type u} [TopologicalSpace X] [MulAction T X]
  [ContinuousSMul T X] [T2Space X] [CompactSpace X] {d : Subgroup T → ℕ}

/-- **Dimension functions for a torus are stably linear** (T. tom Dieck, *Transformation Groups*,
III (5.16)). -/
theorem exists_characters (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    (hfin : (range fun x : X => stabilizer T x).Finite) (hd : HasDimensions X d) :
    ∃ (m m' : ℕ) (χ : Fin m → T →ₜ* Circle) (χ' : Fin m' → T →ₜ* Circle),
      (∀ i, Function.Surjective (χ i)) ∧ (∀ i, Function.Surjective (χ' i)) ∧
        ∀ L : Subgroup T, IsClosed (L : Set T) →
          d L + 2 * count χ' L = d ⊤ + 2 * count χ L := by
  classical
  have := hT.isTopologicalGroup
  have hcl (c : T →ₜ* Circle) : IsClosed (c.toMonoidHom.ker : Set T) :=
    isClosed_singleton.preimage c.continuous
  -- the kernels with `d(S) ≠ d(T)`
  let 𝒟 : Set (Subgroup T) := ⋃ P ∈ {P | P ∈ (range fun x : X => stabilizer T x) ∧ P ≠ ⊤},
    {S | (∃ c : T →ₜ* Circle, Function.Surjective c ∧ S = c.toMonoidHom.ker) ∧ S ≤ P}
  have h𝒟 : 𝒟.Finite := (hfin.subset (sep_subset _ _)).biUnion fun P hP => by
    obtain ⟨⟨x, rfl⟩, hP⟩ := hP
    exact finite_kernels hT (Cech.isClosed_stabilizer x) hP
  let D := h𝒟.toFinset
  have hD (S : Subgroup T) : S ∈ D ↔ ∃ P, (P ∈ (range fun x : X => stabilizer T x) ∧ P ≠ ⊤) ∧
      (∃ c : T →ₜ* Circle, Function.Surjective c ∧ S = c.toMonoidHom.ker) ∧ S ≤ P := by
    rw [Set.Finite.mem_toFinset]
    simp only [𝒟, mem_iUnion, exists_prop]
    exact Iff.rfl
  have hoff (c : T →ₜ* Circle) (hc : Function.Surjective c) (h : c.toMonoidHom.ker ∉ D) :
      d c.toMonoidHom.ker = d ⊤ := by
    have h1 : fixedPoints c.toMonoidHom.ker X = fixedPoints (⊤ : Subgroup T) X := by
      ext x
      refine ⟨fun hx => ?_, fun hx g => hx ⟨g.1, trivial⟩⟩
      have hle : c.toMonoidHom.ker ≤ stabilizer T x := fun g hg => hx ⟨g, hg⟩
      by_contra hne
      refine h ((hD _).mpr ⟨_, ⟨⟨x, rfl⟩, fun htop => hne fun g => ?_⟩, ⟨c, hc, rfl⟩, hle⟩)
      have h2 : g.1 ∈ stabilizer T x := by rw [show stabilizer T x = ⊤ from htop]; trivial
      exact h2
    have h2 := hd _ (hcl c)
    rw [h1] at h2
    exact h2.unique (hd ⊤ isClosed_univ)
  have hpar (c : T →ₜ* Circle) : ∃ a : ℕ, d c.toMonoidHom.ker = d ⊤ + 2 * a := by
    obtain ⟨k, b, -, hb⟩ := exists_multiplicities hT (hcl c)
    obtain ⟨m, -, hm⟩ := hb X d hfin hd
    exact ⟨m.sum fun _ a => a, by rw [hm, Finsupp.mul_sum]⟩
  -- the triangular system
  obtain ⟨n, hn⟩ := exists_sum_eq D fun S => ((d S : ℤ) - d ⊤) / 2
  choose! ψ hψ using fun S (hS : S ∈ D) => ((hD S).mp hS).choose_spec.2.1
  obtain ⟨m, χ, hχ, hc⟩ := exists_family D ψ hψ fun S => (n S).toNat
  obtain ⟨m', χ', hχ', hc'⟩ := exists_family D ψ hψ fun S => (-n S).toNat
  refine ⟨m, m', χ, χ', hχ, hχ', fun L hL => ?_⟩
  have hker (c : T →ₜ* Circle) (hcs : Function.Surjective c) :
      d c.toMonoidHom.ker + 2 * count χ' c.toMonoidHom.ker =
        d ⊤ + 2 * count χ c.toMonoidHom.ker := by
    by_cases hS : c.toMonoidHom.ker ∈ D
    · obtain ⟨a, ha⟩ := hpar c
      have h1 := hn _ hS
      have h2 : (count χ c.toMonoidHom.ker : ℤ) - count χ' c.toMonoidHom.ker = a := by
        rw [hc, hc', Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine (Finset.sum_congr rfl fun S _ => ?_).trans (h1.symm.trans ?_)
        · omega
        · rw [ha]; omega
      omega
    · have h0 (a : Subgroup T → ℕ) : ∑ S ∈ D with c.toMonoidHom.ker ≤ S, a S = 0 := by
        rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
        intro S hSD hle
        obtain ⟨P, hP, -, hSP⟩ := (hD S).mp hSD
        exact hS ((hD _).mpr ⟨P, hP, ⟨c, hcs, rfl⟩, hle.trans hSP⟩)
      rw [hc, hc', h0, h0, hoff c hcs hS]
  -- all closed subgroups
  obtain ⟨k, b, hbs, hb⟩ := exists_multiplicities hT hL
  obtain ⟨a, ha, haL⟩ := hb X d hfin hd
  have hrep {m : ℕ} (χ : Fin m → T →ₜ* Circle) (hχ : ∀ i, Function.Surjective (χ i)) :
      ∃ a : Subtorus k →₀ ℕ, (∀ H, count χ (b H).toMonoidHom.ker = a H) ∧
        count χ L = a.sum fun _ a => a := by
    have : T2Space (RepSphere (charRep.{u} χ)) :=
      inferInstanceAs (T2Space (Metric.sphere (0 : CharSpace.{u} m) 1))
    have : CompactSpace (RepSphere (charRep.{u} χ)) :=
      inferInstanceAs (CompactSpace (Metric.sphere (0 : CharSpace.{u} m) 1))
    obtain ⟨a, ha, haL⟩ := hb (RepSphere (charRep.{u} χ)) _ (finite_stabilizers_repSphere χ)
      (hasDimensions_repSphere χ)
    simp only [count_top hχ, mul_zero, zero_add, ← Finsupp.mul_sum] at ha haL
    exact ⟨a, fun H => by have := ha H; omega, by omega⟩
  obtain ⟨a₁, h₁, h₁L⟩ := hrep χ hχ
  obtain ⟨a₂, h₂, h₂L⟩ := hrep χ' hχ'
  have hsum : a + a₂ = a₁ := Finsupp.ext fun H => by
    have h1 := hker (b H) (hbs H)
    have h2 := ha H
    rw [h₁, h₂] at h1
    change a H + a₂ H = a₁ H
    omega
  rw [← Finsupp.mul_sum] at haL
  rw [haL, h₁L, h₂L, ← hsum, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
  omega

end Characters

end TopComb.TorusRep
