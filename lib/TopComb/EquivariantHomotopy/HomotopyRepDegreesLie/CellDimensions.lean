module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.IsotropyLifting
public import TopComb.EquivariantHomotopy.HomotopyRepLie.ProductDimension
public import TopComb.HomotopyRepresentations.TorusJoins.FixedSetDimension
public import TopComb.TransformationGroups.StraighteningGeneral

/-!
# The dimension of the fixed sets in terms of cells

Let `X` be a `Γ`-complex for a compact group `Γ`, and let `G` act on `X` by a homomorphism
`φ : G → Γ`.

* `TopComb.GCWComplex.hasCoveringDimLE_of_cells`: a closed subset `P` of `X` has covering dimension
  at most `d` if the closed parts of `P` in the open cells do so.
* `TopComb.OrbitBound φ H Λ n d`: the condition `dim (Γ/Λ)^H + n < d` for a nonempty fixed set. It
  says that a cell of type `Γ/Λ` and dimension `n` contributes to `X^H` a space of dimension less
  than `d`. The condition depends only on the conjugacy class of `Λ`, and it is compatible with
  products of groups.
* `TopComb.GCWComplex.hasCoveringDimLT_fixedPoints`: `dim X^H < d` if this condition holds for all
  cells.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

universe u

namespace TopComb

section Cells

variable {G Γ X : Type u} [Group G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [T2Space X]
  [ParacompactSpace X] (K : GCWComplex Γ (univ : Set X)) (φ : G →* Γ)

/-- **Covering dimension in terms of cells.** Let `P` be a closed subset of a finite dimensional
complex. If for every cell and every `r < 1` the set of the points `(q, x) ∈ Γ/Λ × Dⁿ` with
`|x| ≤ r` which belong to `P` has covering dimension at most `d`, then `dim P ≤ d`. -/
theorem GCWComplex.hasCoveringDimLE_of_cells {d : ℕ} {P : Set X}
    (hPK : ∀ n (j : K.cell n) (r : ℝ), r < 1 → HasCoveringDimLE
      {p : OrbitCell φ (K.isotropy n j) n | (K.cells n).orbitMap φ j p ∈ P ∧ p.2.radius ≤ r} d) :
    ∀ m, ∀ E : Set X, IsClosed E → E ⊆ K.skeletonLT m → E ⊆ P → HasCoveringDimLE E d := by
  intro m
  induction m with
  | zero =>
    intro E _ hE _
    have : IsEmpty E := ⟨fun x => by
      have := hE x.2
      rw [K.skeletonLT_zero] at this
      exact this⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  | succ m ih =>
    intro E hE hEm hEH
    have hYm : IsClosed (K.skeletonLT m) := K.isClosed_skeletonLT m
    have : NormalSpace E := hE.isClosedEmbedding_subtypeVal.normalSpace
    refine hasCoveringDimLE_of_isClosed_of_forall_isClosed_compl
      (A := (Subtype.val ⁻¹' K.skeletonLT m : Set E))
      (hYm.preimage continuous_subtype_val) ?_ fun Λ hΛ hΛm => ?_
    · refine TorusRep.hasCoveringDimLE_of_image (ih _ ?_ ?_ ?_) <;>
        rw [Subtype.image_preimage_coe]
      · exact hE.inter hYm
      · exact inter_subset_right
      · exact inter_subset_left.trans hEH
    refine TorusRep.hasCoveringDimLE_of_image ?_
    have hF : IsClosed (Subtype.val '' Λ : Set X) :=
      hE.isClosedEmbedding_subtypeVal.isClosedMap _ hΛ
    have hFm : (Subtype.val '' Λ : Set X) ⊆ K.skeletonLT (m + 1) \ K.skeletonLT m := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hEm x.2, hΛm hx⟩
    have hFH : (Subtype.val '' Λ : Set X) ⊆ P := by
      rintro _ ⟨x, hx, rfl⟩
      exact hEH x.2
    generalize (Subtype.val '' Λ : Set X) = F at hF hFm hFH
    have : NormalSpace F := hF.isClosedEmbedding_subtypeVal.normalSpace
    let c := K.cells m
    let O (j : c.ι) : Set F := Subtype.val ⁻¹' c.openCell j
    have hOcov : ⋃ j, O j = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨j, g, z, hz, hgz⟩ := c.exists_eq x.1 (hFm x.2).1 (hFm x.2).2
      exact mem_iUnion.mpr ⟨j, g, z, hz, hgz⟩
    have hOpen (j : c.ι) : IsOpen (O j) := by
      have h1 : O j = (Subtype.val ⁻¹' (K.skeletonLT (m + 1) \ c.openCell j) : Set F)ᶜ := by
        ext x
        exact ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨(hFm x.2).1, h'⟩⟩
      rw [h1]
      exact ((c.isClosed_diff_openCell (K.isClosed_skeletonLT m) j).preimage
        continuous_subtype_val).isOpen_compl
    have hdisj (x : F) (i j : c.ι) (hi : x ∈ O i) (hj : x ∈ O j) : i = j := by
      obtain ⟨g, z, hz, h2⟩ := hi
      obtain ⟨g', z', hz', h3⟩ := hj
      exact (c.injective hz hz' (h2.trans h3.symm)).1
    refine PointFinite.hasCoveringDimLT_of_isOpen_cover (O := O)
      (fun x => (show {i | x ∈ O i}.Subsingleton from fun i hi j hj => hdisj x i j hi hj).finite)
      hOpen hOcov fun j Λ' hΛ' hΛj => ?_
    refine TorusRep.hasCoveringDimLE_of_image ?_
    have hF' : IsClosed (Subtype.val '' Λ' : Set X) :=
      hF.isClosedEmbedding_subtypeVal.isClosedMap _ hΛ'
    have hFj : (Subtype.val '' Λ' : Set X) ⊆ c.openCell j := by
      rintro _ ⟨x, hx, rfl⟩
      exact hΛj hx
    have hFH' : (Subtype.val '' Λ' : Set X) ⊆ P := by
      rintro _ ⟨x, hx, rfl⟩
      exact hFH x.2
    generalize (Subtype.val '' Λ' : Set X) = F' at hF' hFj hFH'
    have : NormalSpace F' := hF'.isClosedEmbedding_subtypeVal.normalSpace
    -- the closed parts of the cell
    let r (l : ℕ) : ℝ := 1 - 1 / ((l : ℝ) + 2)
    have hr (l : ℕ) : r l < 1 := sub_lt_self _ (by positivity)
    have hcont : Continuous (c.orbitMap φ j) := c.continuous_orbitMap φ j
    let Q (l : ℕ) : Set (OrbitCell φ (c.isotropy j) m) :=
      {p | c.orbitMap φ j p ∈ F' ∧ p.2.radius ≤ r l}
    have hQ (l : ℕ) : IsClosed (Q l) := (hF'.preimage hcont).inter
      (isClosed_le (FixedDisk.continuous_radius.comp continuous_snd) continuous_const)
    have hQe (l : ℕ) : IsClosedEmbedding fun p : Q l => c.orbitMap φ j p := by
      have : CompactSpace (Q l) := isCompact_iff_compactSpace.mp (hQ l).isCompact
      refine (hcont.comp continuous_subtype_val).isClosedEmbedding fun p p' h => ?_
      have hp : p.1 ∉ OrbitCell.boundary φ (c.isotropy j) m := fun h' =>
        ((show p.1.2.radius = 1 from h') ▸ p.2.2).not_gt (hr l)
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj (c.orbitMap_inj φ hp h)).2)
    refine hasCoveringDimLE_of_countable_isClosed_cover
      (F := fun l : ℕ => (Subtype.val ⁻¹' range (fun p : Q l => c.orbitMap φ j p) : Set F'))
      (fun l => (hQe l).isClosed_range.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => ?_) fun l => ?_
    · obtain ⟨g, z, hz, hy⟩ := hFj x.2
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      have h1 : 1 / ((l : ℝ) + 2) ≤ 1 / ((l : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : ‖z.1‖ ≤ r l := by
        change _ ≤ 1 - 1 / ((l : ℝ) + 2)
        linarith
      exact mem_iUnion.mpr ⟨l, ⟨⟨((g : Γ ⧸ c.isotropy j), z), by
        rw [show c.orbitMap φ j ((g : Γ ⧸ c.isotropy j), z) = x.1 from hy]
        exact x.2, h2⟩, hy⟩⟩
    · have h0 : HasCoveringDimLE (Q l) d :=
        (hQ l).hasCoveringDimLE_of_subset
          (show Q l ⊆ {p | c.orbitMap φ j p ∈ P ∧ p.2.radius ≤ r l} from
            fun p hp => ⟨hFH' hp.1, hp.2⟩) (hPK m j (r l) (hr l))
      have h1 : HasCoveringDimLE (range (fun p : Q l => c.orbitMap φ j p)) d :=
        ((hQe l).isEmbedding.toHomeomorph.hasCoveringDimLE _).mp h0
      refine TorusRep.hasCoveringDimLE_of_image ?_
      rw [Subtype.image_preimage_coe]
      exact (hF'.inter (hQe l).isClosed_range).hasCoveringDimLE_of_subset inter_subset_right h1

end Cells

/-! ### The orbits -/

section Orbits

variable {G Γ Γ' : Type u} [Group G] [Group Γ] [TopologicalSpace Γ] [Group Γ']
  [TopologicalSpace Γ']

/-- **The contribution of a cell to a fixed set.** If `(Γ/Λ)^H` is not empty, then
`dim (Γ/Λ)^H + n < d`. Here `H` is a subgroup of `G`, and `G` acts on `Γ/Λ` by `φ : G → Γ`. -/
def OrbitBound (φ : G →* Γ) (H : Subgroup G) (Λ : Subgroup Γ) (n d : ℕ) : Prop :=
  (fixedPoints H (OrbitRes φ Λ)).Nonempty →
    ∃ a, HasCoveringDimLE (fixedPoints H (OrbitRes φ Λ)) a ∧ a + n < d

/-- The condition is monotone in `d`. -/
theorem OrbitBound.mono {φ : G →* Γ} {H : Subgroup G} {Λ : Subgroup Γ} {n d d' : ℕ}
    (h : OrbitBound φ H Λ n d) (hd : d ≤ d') : OrbitBound φ H Λ n d' := fun hne =>
  let ⟨a, ha, hlt⟩ := h hne
  ⟨a, ha, hlt.trans_le hd⟩

variable [CompactSpace Γ]

omit [CompactSpace Γ] in
/-- The space `Γ/Λ` is metrizable. -/
theorem OrbitRes.metrizableSpace [CompactSpace Γ] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (φ : G →* Γ) {Λ : Subgroup Γ} (hΛ : IsClosed (Λ : Set Γ)) :
    MetrizableSpace (OrbitRes φ Λ) := by
  have := hΓ.isTopologicalGroup
  have : IsClosed (Λ : Set Γ) := hΛ
  exact (isGENR_of_isPretransitive (X := Γ ⧸ Λ) hΓ).isENR.metrizableSpace

/-- The condition is inherited along injective equivariant maps of orbits. -/
theorem OrbitBound.of_injective {φ : G →* Γ} {φ' : G →* Γ'} {H : Subgroup G} {Λ : Subgroup Γ}
    {Λ' : Subgroup Γ'} [MetrizableSpace (OrbitRes φ' Λ')] {n d : ℕ}
    {f : OrbitRes φ Λ → OrbitRes φ' Λ'}
    (hf : Continuous f) (hfi : Function.Injective f) (hfG : ∀ (g : G) x, f (g • x) = g • f x)
    (h : OrbitBound φ' H Λ' n d) : OrbitBound φ H Λ n d := by
  rintro ⟨x, hx⟩
  have hm (x : OrbitRes φ Λ) (hx : x ∈ fixedPoints H (OrbitRes φ Λ)) :
      f x ∈ fixedPoints H (OrbitRes φ' Λ') := fun k =>
    (hfG k x).symm.trans (congrArg f (hx k))
  obtain ⟨a, ha, hlt⟩ := h ⟨f x, hm x hx⟩
  refine ⟨a, ?_, hlt⟩
  let i : fixedPoints H (OrbitRes φ Λ) → fixedPoints H (OrbitRes φ' Λ') :=
    fun x => ⟨f x, hm x x.2⟩
  have hi : IsEmbedding i := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    ((hf.isClosedEmbedding hfi).isEmbedding.comp IsEmbedding.subtypeVal)
  exact hi.hasCoveringDimLE ha

/-- The condition depends only on the conjugacy class of `Λ`. -/
theorem OrbitBound.conj (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {φ : G →* Γ}
    {H : Subgroup G} {Λ : Subgroup Γ}
    (hΛ : IsClosed (Λ : Set Γ)) {n d : ℕ} (h : OrbitBound φ H Λ n d) (g : Γ) :
    OrbitBound φ H (Λ.map (MulAut.conj g).toMonoidHom) n d := by
  have := hΓ.isTopologicalGroup
  have := OrbitRes.metrizableSpace hΓ φ hΛ
  have key (a b : Γ) : a⁻¹ * b ∈ Λ.map (MulAut.conj g).toMonoidHom ↔ (a * g)⁻¹ * (b * g) ∈ Λ := by
    rw [Subgroup.mem_map_equiv]
    refine iff_of_eq (congrArg (· ∈ Λ) ?_)
    simp [mul_assoc]
  let f : Γ ⧸ Λ.map (MulAut.conj g).toMonoidHom → Γ ⧸ Λ :=
    Quotient.map' (· * g) fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact (key a b).mp hab
  refine OrbitBound.of_injective (f := f) ?_ ?_ ?_ h
  · exact (continuous_mul_const g).quotient_map' _
  · intro a b hab
    induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    exact QuotientGroup.eq.mpr ((key a b).mpr (QuotientGroup.eq.mp hab))
  · intro k x
    induction x using Quotient.inductionOn' with | h x =>
    exact congrArg (QuotientGroup.mk (s := Λ)) (mul_assoc _ _ _)

variable [CompactSpace Γ'] {φ : G →* Γ} {φ' : G →* Γ'} {H : Subgroup G} {A : Subgroup Γ}
  {B : Subgroup Γ'} {n m d d' : ℕ}

/-- Cells of the first factor of a join. -/
theorem OrbitBound.prod_top (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hA : IsClosed (A : Set Γ))
    (h : OrbitBound φ H A n d) : OrbitBound (φ.prod φ') H (A.prod ⊤) n d := by
  have := OrbitRes.metrizableSpace hΓ φ hA
  let f : (Γ × Γ') ⧸ A.prod (⊤ : Subgroup Γ') → Γ ⧸ A := Quotient.map' Prod.fst fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab.1
  refine OrbitBound.of_injective (f := f) (continuous_fst.quotient_map' _) ?_ ?_ h
  · intro a b hab
    induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp hab, trivial⟩
  · intro k x
    induction x using Quotient.inductionOn' with | h x => rfl

/-- Cells of the second factor of a join. -/
theorem OrbitBound.top_prod (hΓ' : TopologicalGroup.IsFiniteDimRealLieGroup Γ')
    (hB : IsClosed (B : Set Γ'))
    (h : OrbitBound φ' H B n d) : OrbitBound (φ.prod φ') H ((⊤ : Subgroup Γ).prod B) n d := by
  have := OrbitRes.metrizableSpace hΓ' φ' hB
  let f : (Γ × Γ') ⧸ (⊤ : Subgroup Γ).prod B → Γ' ⧸ B := Quotient.map' Prod.snd fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab.2
  refine OrbitBound.of_injective (f := f) (continuous_snd.quotient_map' _) ?_ ?_ h
  · intro a b hab
    induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    exact QuotientGroup.eq.mpr ⟨trivial, QuotientGroup.eq.mp hab⟩
  · intro k x
    induction x using Quotient.inductionOn' with | h x => rfl

/-- **Joins of cells**: the dimensions of the fixed sets of the orbits are added. -/
theorem OrbitBound.prod (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hΓ' : TopologicalGroup.IsFiniteDimRealLieGroup Γ')
    (hA : IsClosed (A : Set Γ)) (hB : IsClosed (B : Set Γ'))
    (h : OrbitBound φ H A n d) (h' : OrbitBound φ' H B m d') :
    OrbitBound (φ.prod φ') H (A.prod B) (n + 1 + m) (d + d') := by
  have := OrbitRes.metrizableSpace hΓ φ hA
  have := OrbitRes.metrizableSpace hΓ' φ' hB
  have := hΓ.isTopologicalGroup
  have := hΓ'.isTopologicalGroup
  let _ := metrizableSpaceMetric (OrbitRes φ A)
  let _ := metrizableSpaceMetric (OrbitRes φ' B)
  let f : (Γ × Γ') ⧸ A.prod B → OrbitRes φ A × OrbitRes φ' B := fun x =>
    (Quotient.map' (s₂ := QuotientGroup.leftRel A) Prod.fst (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab.1) x, Quotient.map' (s₂ := QuotientGroup.leftRel B) Prod.snd (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab.2) x)
  have hf : Continuous f :=
    (continuous_fst.quotient_map' _).prodMk (continuous_snd.quotient_map' _)
  have hfi : Function.Injective f := by
    intro a b hab
    induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp (congrArg Prod.fst hab),
      QuotientGroup.eq.mp (congrArg Prod.snd hab)⟩
  have hfG (g : G) (x : OrbitRes (φ.prod φ') (A.prod B)) : f (g • x) = g • f x := by
    induction x using Quotient.inductionOn' with | h x => rfl
  have hm (x : OrbitRes (φ.prod φ') (A.prod B)) (hx : x ∈ fixedPoints H (OrbitRes _ _)) :
      (f x).1 ∈ fixedPoints H (OrbitRes φ A) ∧ (f x).2 ∈ fixedPoints H (OrbitRes φ' B) :=
    ⟨fun k => (congrArg Prod.fst (hfG k x)).symm.trans (congrArg (fun y => (f y).1) (hx k)),
      fun k => (congrArg Prod.snd (hfG k x)).symm.trans (congrArg (fun y => (f y).2) (hx k))⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, hlt⟩ := h ⟨_, (hm x hx).1⟩
  obtain ⟨b, hb, hlt'⟩ := h' ⟨_, (hm x hx).2⟩
  refine ⟨a + b, ?_, by omega⟩
  let i : fixedPoints H (OrbitRes (φ.prod φ') (A.prod B)) →
      fixedPoints H (OrbitRes φ A) × fixedPoints H (OrbitRes φ' B) :=
    fun x => (⟨_, (hm x x.2).1⟩, ⟨_, (hm x x.2).2⟩)
  have hi : IsEmbedding i := (IsEmbedding.of_comp_iff
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)).mp
    ((hf.isClosedEmbedding hfi).isEmbedding.comp IsEmbedding.subtypeVal)
  exact hi.hasCoveringDimLE (hasCoveringDimLE_prod ha hb)

end Orbits

/-- **The dimension of the fixed sets.** If the condition `OrbitBound` holds for all cells of the
finite dimensional complex `X`, then `dim X^H < d`. -/
theorem GCWComplex.hasCoveringDimLT_fixedPoints {G Γ X : Type u} [Group G] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [MulAction G X]
    (K : GCWComplex Γ (univ : Set X)) {φ : G →* Γ} (hφ : ∀ (g : G) (x : X), g • x = φ g • x)
    {N : ℕ} (hN : K.skeletonLT N = univ) {H : Subgroup G} {d : ℕ}
    (hc : IsClosed (fixedPoints H X))
    (h : ∀ n (j : K.cell n), OrbitBound φ H (K.isotropy n j) n d) :
    HasCoveringDimLT (fixedPoints H X) d := by
  have := hΓ.isTopologicalGroup
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  -- a point of the fixed set in the interior of a cell
  have hfix (n) (j : K.cell n) (p : OrbitCell φ (K.isotropy n j) n) (hp : p.2.radius < 1)
      (hpH : (K.cells n).orbitMap φ j p ∈ fixedPoints H X) :
      p.1 ∈ fixedPoints H (OrbitRes φ (K.isotropy n j)) := fun k => by
    have h1 : (K.cells n).orbitMap φ j ((k : G) • p) = (K.cells n).orbitMap φ j p :=
      ((K.cells n).orbitMap_smul φ j hφ k p).trans (hpH k)
    have h2 : (k : G) • p ∉ OrbitCell.boundary φ (K.isotropy n j) n := hp.ne
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj ((K.cells n).orbitMap_inj φ h2 h1)).2)
  rcases d with - | d
  · refine hasCoveringDimLT_zero_iff.mpr ⟨fun x => ?_⟩
    obtain ⟨⟨n, j⟩, g, z, hz, hx⟩ := K.exists_openCell x.1
    obtain ⟨a, -, ha⟩ := h n j ⟨_, hfix n j ((g : Γ ⧸ K.isotropy n j), z) hz
      (show g • K.charMap n j z ∈ _ from hx ▸ x.2)⟩
    exact Nat.not_lt_zero _ ha
  refine K.hasCoveringDimLE_of_cells φ (P := fixedPoints H X) (fun n j r hr => ?_) N _ hc
    (by rw [hN]; exact subset_univ _) subset_rfl
  let S := {p : OrbitCell φ (K.isotropy n j) n |
    (K.cells n).orbitMap φ j p ∈ fixedPoints H X ∧ p.2.radius ≤ r}
  change HasCoveringDimLE S d
  have hS (p : S) := hfix n j p.1 (p.2.2.trans_lt hr) p.2.1
  rcases isEmpty_or_nonempty S with hne | ⟨⟨p₀⟩⟩
  · exact hasCoveringDimLT_of_isEmpty _ _
  obtain ⟨a, ha, hlt⟩ := h n j ⟨_, hS p₀⟩
  have := OrbitRes.metrizableSpace hΓ φ ((K.cells n).isClosed_isotropy j)
  let e : CubeDisk n → EuclideanSpace ℝ (Fin n) := fun x => WithLp.toLp 2 (x : Fin n → ℝ)
  have he : IsEmbedding e :=
    (PiLp.homeomorph 2 fun _ : Fin n => ℝ).symm.isEmbedding.comp IsEmbedding.subtypeVal
  let i : S → fixedPoints H (OrbitRes φ (K.isotropy n j)) × EuclideanSpace ℝ (Fin n) :=
    fun p => (⟨p.1.1, hS p⟩, e p.1.2)
  have hi : IsEmbedding i := by
    refine (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.prodMap .id)).mp ?_
    exact (IsEmbedding.id.prodMap he).comp IsEmbedding.subtypeVal
  refine hi.hasCoveringDimLE (coveringDim_le_iff.mp
    ((coveringDim_prod_euclideanSpace_le n).trans ?_))
  refine (add_le_add_left (coveringDim_le_iff.mpr ha) _).trans ?_
  exact_mod_cast Nat.lt_succ_iff.mp hlt

end TopComb
