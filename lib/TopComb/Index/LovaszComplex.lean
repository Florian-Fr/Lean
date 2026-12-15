module

public import TopComb.Index.BoxComplexB
public import TopComb.Index.Subdivision
public import TopComb.Nerve.FiberLemma
public import TopComb.Nerve.LevelN
public import TopComb.Nerve.NeighborhoodComplex
public import PaperLib.Topology.BorsukUlam.SimplicialDold

/-!
# The Lovász complex `L(G)`

For a finite graph `G` and a set `A` of vertices, `CN(A)` is the set of common neighbors of `A`.
A set `A` is closed if `CN²(A) = A`. The Lovász complex `L(G)` is the order complex of the closed
sets `A` that are faces of the neighborhood complex `N(G)` (nonempty with a common neighbor), a
subcomplex of `sd N(G)`; `CN` is a free simplicial `ℤ₂`-action on it (J. Matoušek, *Using the
Borsuk–Ulam Theorem*, proof of Lemma 5.9.5, pp. 131–132).

* `TopComb.Lovasz.lovaszComplex G`, with `CN` as a simplicial action of `ℤˣ`, free on the
  realization (`isFreeAction_lovaszComplex`);
* `TopComb.Lovasz.exists_deformationRetraction`: **Lemma 5.9.5(i)**: `|L(G)|` is a (strong)
  deformation retract of `|N(G)|`. The inclusion is `|L(G)| → |sd N(G)| ≅ |N(G)|`, the retraction
  is induced by the monotone map `A ↦ CN²(A)`, and the deformation is the straight-line homotopy in
  `|N(G)|`: a point and its image lie in the simplex `CN²(A)` of `N(G)`, where `A` is the largest
  face of the chain carrying the point;
* `TopComb.Lovasz.lovaszBoxMap`: **Lemma 5.9.5(ii)**: an equivariant map `|L(G)| → |B(G)|`,
  induced by the map `A₀ ⊂ ⋯ ⊂ A_k ↦ A₀ ⊎ CN(A_k)` from `sd L(G)` to `sd B(G)`, which reverses
  inclusion and commutes with the actions.

Simplicial complexes here contain every vertex, so `N(G)` is taken on the non-isolated vertices
(`TopComb.Lovasz.nbhdComplex`), which are its vertices in the book as well.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace TopComb.Lovasz

open Shores

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Common neighbors and closed sets -/

/-- The common neighbors `CN(A)` of a set `A` of non-isolated vertices, among the non-isolated
vertices (for nonempty `A`, every common neighbor is non-isolated). -/
def cn (A : Finset (Vert G)) : Finset (Vert G) := univ.filter fun w => ∀ a ∈ A, G.Adj a w

variable {G}

@[simp] theorem mem_cn {A : Finset (Vert G)} {w : Vert G} : w ∈ cn G A ↔ ∀ a ∈ A, G.Adj a w := by
  simp [cn]

theorem cn_anti {A B : Finset (Vert G)} (h : A ⊆ B) : cn G B ⊆ cn G A :=
  fun _ hw => mem_cn.2 fun a ha => mem_cn.1 hw a (h ha)

theorem subset_cn_cn (A : Finset (Vert G)) : A ⊆ cn G (cn G A) :=
  fun a ha => mem_cn.2 fun _ hw => (mem_cn.1 hw a ha).symm

theorem cn_cn_cn (A : Finset (Vert G)) : cn G (cn G (cn G A)) = cn G A :=
  Subset.antisymm (cn_anti (subset_cn_cn A)) (subset_cn_cn _)

/-- `CN` turns unions into intersections. -/
theorem cn_sup {ι : Type*} (s : Finset ι) (f : ι → Finset (Vert G)) :
    cn G (s.sup f) = s.inf fun i => cn G (f i) := by
  ext w
  simp only [mem_cn, Finset.mem_sup, Finset.mem_inf]
  exact ⟨fun h i hi a ha => h a ⟨i, hi, ha⟩, fun h a ⟨i, hi, ha⟩ => h i hi a ha⟩

/-- No vertex is adjacent to itself: a nonempty set is not contained in its common
neighbors. -/
theorem not_subset_cn {A : Finset (Vert G)} (hA : A.Nonempty) : ¬ A ⊆ cn G A := fun h =>
  let ⟨a, ha⟩ := hA
  G.loopless.irrefl _ (mem_cn.1 (h ha) a ha)

variable (G)

/-- A set `A` of vertices is **closed** if `CN²(A) = A`; together with `A ≠ ∅ ≠ CN(A)`, these are
the vertices of `L(G)`. -/
def IsCNClosed (A : Finset (Vert G)) : Prop :=
  A.Nonempty ∧ (cn G A).Nonempty ∧ cn G (cn G A) = A

/-- The closed sets that are faces of `N(G)`, ordered by inclusion. -/
abbrev Closed : Type _ := {A : Finset (Vert G) // IsCNClosed G A}

variable {G}

/-- `CN` maps closed sets to closed sets. -/
def cnClosed (A : Closed G) : Closed G :=
  ⟨cn G A.1, A.2.2.1, by rw [A.2.2.2]; exact A.2.1, by rw [A.2.2.2]⟩

@[simp] theorem cnClosed_val (A : Closed G) : (cnClosed A).1 = cn G A.1 := rfl

theorem cnClosed_involutive : Function.Involutive (cnClosed (G := G)) :=
  fun A => Subtype.ext A.2.2.2

theorem cnClosed_antitone : Antitone (cnClosed (G := G)) := fun _ _ h => cn_anti h

/-- A closed set and its common neighbors are never comparable. -/
theorem not_le_cnClosed (A : Closed G) : ¬ A ≤ cnClosed A :=
  not_subset_cn A.2.1

theorem not_cnClosed_le (A : Closed G) : ¬ cnClosed A ≤ A := fun h =>
  not_subset_cn A.2.2.1 (fun _ hb => by rw [A.2.2.2]; exact h hb)

instance : MulAction ℤˣ (Closed G) := Z2.ofInvolution cnClosed cnClosed_involutive

theorem closed_neg_one_smul (A : Closed G) : (-1 : ℤˣ) • A = cnClosed A :=
  Z2.ofInvolution_neg_one_smul cnClosed_involutive A

variable (G)

/-! ### The Lovász complex -/

/-- The **Lovász complex** `L(G)`: the order complex of the closed sets, the chains
`A₁ ⊂ ⋯ ⊂ A_k` of closed faces of `N(G)` (proof of Lemma 5.9.5 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 131). -/
abbrev lovaszComplex : AbstractSimplicialComplex (Closed G) := orderComplex (Closed G)

/-- An antitone map sends chains to chains. -/
theorem image_mem_orderComplex_of_antitone {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq Q]
    {f : P → Q} (hf : Antitone f) {s : Finset P} (hs : s ∈ orderComplex P) :
    s.image f ∈ orderComplex Q := by
  rw [mem_orderComplex_iff] at hs ⊢
  refine ⟨hs.1.image _, ?_⟩
  simpa only [Finset.coe_image] using hf.isChain_image hs.2

theorem image_cnClosed_mem {s : Finset (Closed G)} (hs : s ∈ lovaszComplex G) :
    s.image cnClosed ∈ lovaszComplex G :=
  image_mem_orderComplex_of_antitone cnClosed_antitone hs

/-- `CN` is a simplicial action of `ℤˣ` on `L(G)`. -/
instance : (lovaszComplex G).IsSimplicialAction ℤˣ where
  smul_mem g s hs := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · convert hs
      ext A
      simp
    · rw [Finset.map_eq_image]
      convert image_cnClosed_mem G hs using 2
      exact funext closed_neg_one_smul

instance : MulAction ℤˣ (lovaszComplex G).Realization :=
  (lovaszComplex G).realizationMulAction ℤˣ

instance : ContinuousConstSMul ℤˣ (lovaszComplex G).Realization :=
  (lovaszComplex G).continuousConstSMul_realization ℤˣ

/-- The action of `ℤˣ` on `|L(G)|` is free (p. 131): a chain never contains a closed set together
with its common neighbors. -/
theorem isFreeAction_lovaszComplex : IsFreeAction ℤˣ (lovaszComplex G).Realization := by
  refine AbstractSimplicialComplex.IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer
    (lovaszComplex G) ℤˣ fun g s hs hg => ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  exfalso
  obtain ⟨A, hA⟩ := (mem_orderComplex_iff.1 hs).1
  have hcA : cnClosed A ∈ s := by
    rw [← hg, Finset.mem_map]
    exact ⟨A, hA, closed_neg_one_smul A⟩
  rcases le_or_le_of_mem_orderComplex hs hA hcA with h | h
  · exact not_le_cnClosed A h
  · exact not_cnClosed_le A h

/-! ### Realizations of simplicial actions -/

/-- The action of `g` on a realization is the map induced by the simplicial map `v ↦ g • v`. -/
theorem smul_eq_realizationMap {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    [MulAction ℤˣ ι] [K.IsSimplicialAction ℤˣ] (g : ℤˣ) (x : K.Realization) :
    (letI := K.realizationMulAction ℤˣ; g • x) = (K.smulSimplicialMap g).realizationMap x := by
  apply Subtype.ext
  rw [K.realizationMulAction_smul_val, SimplicialMap.realizationMap_val]
  rfl

theorem image_smulSimplicialMap {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    [MulAction ℤˣ ι] [K.IsSimplicialAction ℤˣ] (g : ℤˣ) (s : Finset ι) :
    s.image (K.smulSimplicialMap g) = s.image (g • ·) :=
  Finset.image_congr fun v _ => K.smulSimplicialMap_apply g v

/-- A monotone map sends chains to chains. -/
theorem image_mem_orderComplex_of_monotone {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq Q]
    {f : P → Q} (hf : Monotone f) {s : Finset P} (hs : s ∈ orderComplex P) :
    s.image f ∈ orderComplex Q := by
  rw [mem_orderComplex_iff] at hs ⊢
  refine ⟨hs.1.image _, ?_⟩
  simpa only [Finset.coe_image] using hf.isChain_image hs.2

/-! ### Lemma 5.9.5(ii): an equivariant map `L(G) → B(G)` -/

/-- The largest set `A_k` of a chain. -/
def chainTop (σ : Face (lovaszComplex G).toPreAbstractSimplicialComplex) : Finset (Vert G) :=
  σ.1.sup Subtype.val

/-- The smallest set `A₀` of a chain. -/
def chainBot (σ : Face (lovaszComplex G).toPreAbstractSimplicialComplex) : Finset (Vert G) :=
  σ.1.inf Subtype.val

variable {G}

/-- The largest set of a chain belongs to the chain. -/
theorem exists_mem_chainTop (σ : Face (lovaszComplex G).toPreAbstractSimplicialComplex) :
    ∃ A ∈ σ.1, A.1 = chainTop G σ := by
  have hσ : σ.1 ∈ lovaszComplex G := σ.2
  have hne : σ.1.Nonempty := (mem_orderComplex_iff.1 hσ).1
  have h := Finset.sup'_mem {X | ∃ A ∈ σ.1, A.1 = X} (by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      rcases le_or_le_of_mem_orderComplex hσ hA hB with h | h
      · exact ⟨B, hB, (sup_eq_right.2 h).symm⟩
      · exact ⟨A, hA, (sup_eq_left.2 h).symm⟩)
    σ.1 hne Subtype.val fun A hA => ⟨A, hA, rfl⟩
  rwa [Finset.sup'_eq_sup] at h

theorem chainBot_subset_chainTop (σ : Face (lovaszComplex G).toPreAbstractSimplicialComplex) :
    chainBot G σ ⊆ chainTop G σ := by
  obtain ⟨A, hA, -⟩ := exists_mem_chainTop σ
  exact (Finset.inf_le hA).trans (Finset.le_sup (f := Subtype.val) hA)

theorem mk_mem_boxComplex (σ : Face (lovaszComplex G).toPreAbstractSimplicialComplex) :
    mk (chainBot G σ) (cn G (chainTop G σ)) ∈ boxComplex G := by
  obtain ⟨A, -, hA⟩ := exists_mem_chainTop σ
  have hc : (cn G (chainTop G σ)).Nonempty := hA ▸ A.2.2.1
  obtain ⟨w, hw⟩ := hc
  obtain ⟨a, ha⟩ : (chainTop G σ).Nonempty := hA ▸ A.2.1
  refine ⟨mk_nonempty_of_right ⟨w, hw⟩, ?_, ⟨w, ?_⟩, ⟨a, ?_⟩⟩ <;> simp only [left_mk, right_mk]
  · exact fun a ha b hb => mem_cn.1 hb a (chainBot_subset_chainTop σ ha)
  · exact fun b hb => mem_cn.1 hw b (chainBot_subset_chainTop σ hb)
  · exact fun b hb => (mem_cn.1 hb a ha).symm

variable (G)

/-- The map `A₀ ⊂ ⋯ ⊂ A_k ↦ A₀ ⊎ CN(A_k)` from the faces of `L(G)` to the faces of `B(G)`
(p. 132). -/
def boxFace (σ : Face (lovaszComplex G).toPreAbstractSimplicialComplex) :
    Face (boxComplex G).toPreAbstractSimplicialComplex :=
  ⟨mk (chainBot G σ) (cn G (chainTop G σ)), mk_mem_boxComplex σ⟩

variable {G}

theorem boxFace_antitone : Antitone (boxFace G) := fun _ _ h =>
  mk_subset_mk (Finset.inf_mono (face_le_iff.1 h)) (cn_anti (Finset.sup_mono (face_le_iff.1 h)))

theorem boxFace_smul (g : ℤˣ) (σ : Face (lovaszComplex G).toPreAbstractSimplicialComplex) :
    boxFace G (faceOrderHom ((lovaszComplex G).smulSimplicialMap g) σ) =
      faceOrderHom ((boxComplex G).smulSimplicialMap g) (boxFace G σ) := by
  apply Subtype.ext
  rw [coe_faceOrderHom_apply, image_smulSimplicialMap]
  change mk (chainBot G _) (cn G (chainTop G _)) =
    (mk (chainBot G σ) (cn G (chainTop G σ))).image (g • ·)
  simp only [chainBot, chainTop, coe_faceOrderHom_apply, image_smulSimplicialMap]
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [one_smul, Finset.image_id']
  · rw [show ((-1 : ℤˣ) • · : Shores (Vert G) → Shores (Vert G)) = swap from
      funext Shores.neg_one_smul, image_swap_mk,
      show ((-1 : ℤˣ) • · : Closed G → Closed G) = cnClosed from funext closed_neg_one_smul]
    simp only [Finset.inf_image, Finset.sup_image]
    congr 1
    · rw [cn_sup]
      rfl
    · rw [cn_sup]
      exact Finset.inf_congr rfl fun A _ => A.2.2.2

variable (G) in
/-- The simplicial map `sd L(G) → sd B(G)` of p. 132. -/
def sdBoxMap :
    SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (lovaszComplex G).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (boxComplex G).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex where
  toFun := boxFace G
  map_face' _ hs := image_mem_orderComplex_of_antitone boxFace_antitone hs

variable (G)

/-- **Lemma 5.9.5(ii)**: an equivariant map `|L(G)| → |B(G)|`, the map `sd L(G) → sd B(G)`,
`A₀ ⊂ ⋯ ⊂ A_k ↦ A₀ ⊎ CN(A_k)`, between the barycentric subdivisions. -/
def lovaszBoxMap :
    EquivariantMap ℤˣ (lovaszComplex G).Realization (boxComplex G).Realization where
  toContinuousMap :=
    ((barycentricSubdivisionRealizationHomeomorph (boxComplex G) : C(_, _)).comp
      (sdBoxMap G).realizationMap).comp
      ((barycentricSubdivisionRealizationHomeomorph (lovaszComplex G)).symm : C(_, _))
  map_smul' g x := by
    obtain ⟨y, rfl⟩ := (barycentricSubdivisionRealizationHomeomorph (lovaszComplex G)).surjective x
    change barycentricSubdivisionRealizationHomeomorph (boxComplex G) ((sdBoxMap G).realizationMap
        ((barycentricSubdivisionRealizationHomeomorph (lovaszComplex G)).symm
          (g • barycentricSubdivisionRealizationHomeomorph (lovaszComplex G) y))) =
      g • barycentricSubdivisionRealizationHomeomorph (boxComplex G) ((sdBoxMap G).realizationMap
        ((barycentricSubdivisionRealizationHomeomorph (lovaszComplex G)).symm
          (barycentricSubdivisionRealizationHomeomorph (lovaszComplex G) y)))
    rw [Homeomorph.symm_apply_apply, smul_eq_realizationMap, smul_eq_realizationMap]
    have h1 : ((lovaszComplex G).smulSimplicialMap g).realizationMap
        (barycentricSubdivisionRealizationHomeomorph (lovaszComplex G) y) =
        barycentricSubdivisionRealizationHomeomorph (lovaszComplex G)
          ((barycentricSubdivisionMap ((lovaszComplex G).smulSimplicialMap g)).realizationMap
            y) := by
      rw [barycentricSubdivisionRealizationHomeomorph_apply,
        barycentricSubdivisionRealizationHomeomorph_apply]
      exact (barycentricSubdivisionRealizationMap_realizationMap _ (MulAction.injective g) y).symm
    have hcomm : (sdBoxMap G).comp
        (barycentricSubdivisionMap ((lovaszComplex G).smulSimplicialMap g)) =
        (barycentricSubdivisionMap ((boxComplex G).smulSimplicialMap g)).comp (sdBoxMap G) :=
      DFunLike.ext _ _ fun σ => by
        rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply, coe_barycentricSubdivisionMap,
          coe_barycentricSubdivisionMap]
        exact boxFace_smul g σ
    have h2 := congrArg (fun φ => φ.realizationMap y) hcomm
    simp only [SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply] at h2
    rw [h1, Homeomorph.symm_apply_apply, h2, barycentricSubdivisionRealizationHomeomorph_apply,
      barycentricSubdivisionRealizationHomeomorph_apply]
    exact barycentricSubdivisionRealizationMap_realizationMap _ (MulAction.injective g) _

/-- `ind L(G) ≤ ind B(G)`. -/
theorem ind_lovaszComplex_le :
    Z2.ind (lovaszComplex G).Realization ≤ Z2.ind (boxComplex G).Realization :=
  Z2.ind_le_of_equivariantMap (lovaszBoxMap G)

/-! ### Lemma 5.9.5(i): `L(G)` is a deformation retract of `N(G)` -/

/-- The **neighborhood complex** `N(G)` on the non-isolated vertices: the nonempty sets with a
common neighbor. -/
def nbhdComplex : AbstractSimplicialComplex (Vert G) where
  faces := {A | A.Nonempty ∧ ∃ v, ∀ a ∈ A, G.Adj a v}
  isRelLowerSet_faces := fun _ hA =>
    ⟨hA.1, fun _ hB hne => ⟨hne, hA.2.imp fun _ hv a ha => hv a (hB ha)⟩⟩
  singleton_mem v := by
    obtain ⟨w, hw⟩ := v.2
    exact ⟨singleton_nonempty v, w, fun a ha => by rw [Finset.mem_singleton.1 ha]; exact hw⟩

variable {G}

theorem cn_nonempty_of_mem {A : Finset (Vert G)} (hA : A ∈ nbhdComplex G) :
    (cn G A).Nonempty := by
  obtain ⟨⟨a, ha⟩, v, hv⟩ := hA
  exact ⟨⟨v, a, (hv a ha).symm⟩, mem_cn.2 hv⟩

/-- `CN²(A)` is a closed face of `N(G)` for every face `A`. -/
theorem isCNClosed_cn_cn {A : Finset (Vert G)} (hA : A ∈ nbhdComplex G) :
    IsCNClosed G (cn G (cn G A)) :=
  ⟨hA.1.mono (subset_cn_cn A), by rw [cn_cn_cn]; exact cn_nonempty_of_mem hA,
    by rw [cn_cn_cn]⟩

theorem mem_nbhdComplex_of_isCNClosed {A : Finset (Vert G)} (hA : IsCNClosed G A) :
    A ∈ nbhdComplex G :=
  let ⟨w, hw⟩ := hA.2.1
  ⟨hA.1, w, mem_cn.1 hw⟩

variable (G)

/-- The inclusion of the closed sets into the faces of `N(G)`. -/
def closedIncl : Closed G →o Face (nbhdComplex G).toPreAbstractSimplicialComplex where
  toFun A := ⟨A.1, mem_nbhdComplex_of_isCNClosed A.2⟩
  monotone' _ _ h := h

/-- The retraction `A ↦ CN²(A)` of the faces of `N(G)` onto the closed sets. -/
def cnClosure : Face (nbhdComplex G).toPreAbstractSimplicialComplex →o Closed G where
  toFun A := ⟨cn G (cn G A.1), isCNClosed_cn_cn A.2⟩
  monotone' _ _ h := cn_anti (cn_anti h)

theorem cnClosure_closedIncl (A : Closed G) : cnClosure G (closedIncl G A) = A :=
  Subtype.ext A.2.2.2

/-- The inclusion `L(G) → sd N(G)` of a subcomplex. -/
def inclMap : SimplicialMap (lovaszComplex G).toPreAbstractSimplicialComplex
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (nbhdComplex G).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex where
  toFun := closedIncl G
  map_face' _ hs := image_mem_orderComplex_of_monotone (closedIncl G).monotone hs

/-- The simplicial map `sd N(G) → L(G)`, `A ↦ CN²(A)`. -/
def retractMap : SimplicialMap
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (nbhdComplex G).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
    (lovaszComplex G).toPreAbstractSimplicialComplex where
  toFun := cnClosure G
  map_face' _ hs := image_mem_orderComplex_of_monotone (cnClosure G).monotone hs

/-- The inclusion `|L(G)| → |sd N(G)| ≅ |N(G)|`. -/
def lovaszIncl : C((lovaszComplex G).Realization, (nbhdComplex G).Realization) :=
  (barycentricSubdivisionRealizationHomeomorph (nbhdComplex G) : C(_, _)).comp
    (inclMap G).realizationMap

/-- The retraction `|N(G)| ≅ |sd N(G)| → |L(G)|` induced by `A ↦ CN²(A)`. -/
def lovaszRetract : C((nbhdComplex G).Realization, (lovaszComplex G).Realization) :=
  (retractMap G).realizationMap.comp
    ((barycentricSubdivisionRealizationHomeomorph (nbhdComplex G)).symm : C(_, _))

theorem lovaszRetract_lovaszIncl :
    Function.LeftInverse (lovaszRetract G) (lovaszIncl G) := fun x => by
  apply Subtype.ext
  change ((retractMap G).realizationMap
    ((barycentricSubdivisionRealizationHomeomorph (nbhdComplex G)).symm
      (barycentricSubdivisionRealizationHomeomorph (nbhdComplex G)
        ((inclMap G).realizationMap x)))).1 = x.1
  rw [Homeomorph.symm_apply_apply, SimplicialMap.realizationMap_val,
    SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
  convert Finsupp.mapDomain_id
  exact cnClosure_closedIncl G _

variable {G} in
/-- The support of a point of `|sd K|` mapped to `|K|` lies in the largest face of its chain. -/
theorem support_subset_of_sd {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (z : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization) {M : Finset ι}
    (hM : ∀ τ ∈ z.1.support, (τ.1 : Finset ι) ⊆ M) :
    (barycentricSubdivisionRealizationHomeomorph K z).1.support ⊆ M := by
  rw [barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val]
  exact Nerve.support_barycentricSubdivisionLinearMap_subset K _ hM

/-- A point of `|N(G)|` and its image under `|ι| ∘ |CN²|` lie in a common simplex of `N(G)`
(p. 132). -/
theorem support_union_mem (y : (nbhdComplex G).Realization) :
    y.1.support ∪ (lovaszIncl G (lovaszRetract G y)).1.support ∈ nbhdComplex G := by
  set e := barycentricSubdivisionRealizationHomeomorph (nbhdComplex G)
  obtain ⟨z, rfl⟩ := e.surjective y
  -- the largest face `M` of the chain carrying `z`
  have hz : z.1.support ∈ orderComplex (Face (nbhdComplex G).toPreAbstractSimplicialComplex) :=
    support_mem _ z
  have hzne := (mem_orderComplex_iff.1 hz).1
  have hM := Finset.sup'_mem {X | ∃ τ ∈ z.1.support, τ.1 = X} (by
      rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
      rcases le_or_le_of_mem_orderComplex hz hσ hτ with h | h
      · exact ⟨τ, hτ, (sup_eq_right.2 (face_le_iff.1 h)).symm⟩
      · exact ⟨σ, hσ, (sup_eq_left.2 (face_le_iff.1 h)).symm⟩)
    z.1.support hzne (fun τ => τ.1) fun τ hτ => ⟨τ, hτ, rfl⟩
  obtain ⟨Mσ, -, hMσ⟩ := hM
  set M := z.1.support.sup' hzne fun τ => τ.1
  have hle : ∀ τ ∈ z.1.support, (τ.1 : Finset (Vert G)) ⊆ M :=
    fun τ hτ => Finset.le_sup' (fun τ : Face _ => τ.1) hτ
  have hMN : M ∈ nbhdComplex G := hMσ ▸ Mσ.2
  have hsub : e z |>.1.support ∪ (lovaszIncl G (lovaszRetract G (e z))).1.support ⊆
      cn G (cn G M) := by
    refine Finset.union_subset ((support_subset_of_sd z hle).trans (subset_cn_cn M)) ?_
    change (e ((inclMap G).realizationMap
      ((retractMap G).realizationMap (e.symm (e z))))).1.support ⊆ _
    rw [e.symm_apply_apply]
    refine support_subset_of_sd _ fun τ hτ => ?_
    rw [SimplicialMap.realizationMap_val] at hτ
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rw [SimplicialMap.realizationMap_val] at hA
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hA)
    exact cn_anti (cn_anti (hle τ' hτ'))
  refine ((nbhdComplex G).isRelLowerSet_faces (mem_nbhdComplex_of_isCNClosed
    (isCNClosed_cn_cn hMN))).2 hsub ?_
  obtain ⟨v, hv⟩ := (nbhdComplex G).isRelLowerSet_faces (support_mem _ (e z)) |>.1
  exact ⟨v, Finset.mem_union_left _ hv⟩

/-- **Lemma 5.9.5(i)**: `|L(G)|` is a deformation retract of `|N(G)|`: the inclusion
`i : |L(G)| → |N(G)|` is an embedding with a retraction `r`, and `i ∘ r` is homotopic to the
identity relative to the image of `i` (the image stays fixed). -/
theorem exists_deformationRetraction :
    ∃ (i : C((lovaszComplex G).Realization, (nbhdComplex G).Realization))
      (r : C((nbhdComplex G).Realization, (lovaszComplex G).Realization)),
      Topology.IsEmbedding i ∧ Function.LeftInverse r i ∧
        (ContinuousMap.id _).HomotopicRel (i.comp r) (Set.range i) := by
  refine ⟨lovaszIncl G, lovaszRetract G, (lovaszRetract_lovaszIncl G).isEmbedding
    (lovaszRetract G).continuous (lovaszIncl G).continuous, lovaszRetract_lovaszIncl G,
    ⟨Nerve.lineHomotopy _ _ (support_union_mem (G := G)) _ ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  change lovaszIncl G x = lovaszIncl G (lovaszRetract G (lovaszIncl G x))
  rw [lovaszRetract_lovaszIncl G x]

/-! ### `N(G)` as the polyhedron of `neighborhoodPre G` -/

/-- A strong deformation retraction transports along a homeomorphism of the ambient space. -/
theorem exists_deformationRetraction_of_homeomorph {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) {i : C(X, Y)} {r : C(Y, X)}
    (hi : Topology.IsEmbedding i) (hr : Function.LeftInverse r i)
    (hH : (ContinuousMap.id Y).HomotopicRel (i.comp r) (Set.range i)) :
    ∃ (i' : C(X, Z)) (r' : C(Z, X)), Topology.IsEmbedding i' ∧ Function.LeftInverse r' i' ∧
      (ContinuousMap.id Z).HomotopicRel (i'.comp r') (Set.range i') := by
  obtain ⟨H⟩ := hH
  refine ⟨(e : C(Y, Z)).comp i, r.comp (e.symm : C(Z, Y)), e.isEmbedding.comp hi,
    fun x => by simp [hr x], ⟨?_⟩⟩
  exact
    { toFun := fun p => e (H (p.1, e.symm p.2))
      continuous_toFun := e.continuous.comp
        (H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp
      prop' := by
        rintro t _ ⟨x, rfl⟩
        change e (H (t, e.symm (e (i x)))) = e (i x)
        rw [Homeomorph.symm_apply_apply, H.eq_fst t ⟨x, rfl⟩]
        rfl }

/-- `nbhdComplex G`, relabeled into `V`, is the neighborhood complex `neighborhoodPre G`. -/
theorem map_nbhdComplex :
    (nbhdComplex G).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype fun v => ∃ w, G.Adj v w) = neighborhoodPre G := by
  ext A
  change A ∈ (nbhdComplex G).toPreAbstractSimplicialComplex.map _ ↔ A ∈ neighborhoodPre G
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_neighborhoodPre]
  constructor
  · rintro ⟨t, ⟨hne, v, hv⟩, rfl⟩
    refine ⟨hne.image _, v, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hv b hb
  · rintro ⟨hne, v, hv⟩
    have hA : ∀ a ∈ A, ∃ w, G.Adj a w := fun a ha => ⟨v, hv a ha⟩
    refine ⟨A.subtype fun a => ∃ w, G.Adj a w, ⟨?_, v, fun a ha => hv a
      (Finset.mem_subtype.1 ha)⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨⟨a, hA a ha⟩, Finset.mem_subtype.2 ha⟩
    · rw [← Finset.map_eq_image]
      exact Finset.subtype_map_of_mem hA

/-- `|N(G)|` on the non-isolated vertices is homeomorphic to the polyhedron of
`neighborhoodPre G`. -/
def nbhdComplexHomeomorph :
    (nbhdComplex G).Realization ≃ₜ Nerve.Poly (neighborhoodPre G) :=
  (Nerve.realizationHomeomorph (nbhdComplex G)).trans
    ((Nerve.relabelHomeomorph _ (Function.Embedding.subtype fun v => ∃ w, G.Adj v w)).trans
      (Nerve.congrHomeomorph (map_nbhdComplex G)))

/-- **Lemma 5.9.5(i)** for the neighborhood complex `neighborhoodPre G` on all vertices:
`|L(G)|` is a deformation retract of its polyhedron. -/
theorem exists_deformationRetraction_neighborhoodPre :
    ∃ (i : C((lovaszComplex G).Realization, Nerve.Poly (neighborhoodPre G)))
      (r : C(Nerve.Poly (neighborhoodPre G), (lovaszComplex G).Realization)),
      Topology.IsEmbedding i ∧ Function.LeftInverse r i ∧
        (ContinuousMap.id _).HomotopicRel (i.comp r) (Set.range i) := by
  obtain ⟨i, r, hi, hr, hH⟩ := exists_deformationRetraction G
  exact exists_deformationRetraction_of_homeomorph (nbhdComplexHomeomorph G) hi hr hH

end TopComb.Lovasz
