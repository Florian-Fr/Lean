module

public import TopComb.KTheory.EquivariantPairs.ConeExactness

/-!
# The cofibre sequence in equivariant K-theory

Let `G` be a finite group. For a pointed `G`-map `j : A → Y` of compact Hausdorff spaces which is a
closed embedding and a map `c : Y → Q` which collapses the image of `j` to the base point the
sequence

`K̃_G(S¹ ∧ Y) → K̃_G(S¹ ∧ A) → K̃_G(Q) → K̃_G(Y) → K̃_G(A)`

is exact.

* `TopComb.exact_reducedKMap_collapse`: exactness at `K̃_G(Y)`.
* `TopComb.bijective_reducedKMap_of_contractible`: if `A` is contractible, then
  `c^* : K̃_G(Q) → K̃_G(Y)` is an isomorphism. The mapping cone of `c` contains the contractible
  space `S¹ ∧ A`, and the quotient is the contractible cone on `Q`; hence the reduced group of the
  mapping cone of `c` is zero.
* `TopComb.exact_coneToLine_coneIncl`, `TopComb.exact_line_coneToLine`: the exact sequence of the
  mapping cone.
* `TopComb.cofibreBoundary`, `TopComb.exact_cofibreBoundary_collapse`,
  `TopComb.exact_line_cofibreBoundary`: the connecting homomorphism and the exactness at `K̃_G(Q)`
  and at `K̃_G(S¹ ∧ A)`.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v

namespace TopComb

open BurnsideRing PointedGSpace

variable {G : Type u} [Group G]

namespace PointedGSpace

/-! ### Suspensions of embeddings and quotients -/

section Suspension

variable (n : ℕ) {A Y Q : PointedGSpace.{v} G} {j : A ⟶ Y} {c : Y ⟶ Q}

theorem suspension_map_smash_mk {V : Type} [NormedAddCommGroup V] [DistribMulAction G V] (j : A ⟶ Y)
    (s : OnePoint V) (a : A) :
    (map ((suspension V).map j)).1 (Smash.mk s a) = Smash.mk s ((map j).1 a) := rfl

theorem suspension_map_injective {V : Type} [NormedAddCommGroup V] [DistribMulAction G V]
    (hj : Function.Injective (map j).1) :
    Function.Injective (map ((suspension V).map j)).1 := by
  have hpt {s : OnePoint V} {a : A} : (Smash.mk s ((map j).1 a) : (suspension V).obj Y) =
      ((suspension V).obj Y).pt ↔ (Smash.mk s a : (suspension V).obj A) =
        ((suspension V).obj A).pt := by
    rw [smash_mk_eq_pt_iff, smash_mk_eq_pt_iff]
    exact or_congr_right ⟨fun h ↦ hj (h.trans (map j).2.symm),
      fun h ↦ (congrArg _ h).trans (map j).2⟩
  intro z z' h
  induction z using Smash.mk_induction with
  | h s a =>
    induction z' using Smash.mk_induction with
    | h s' a' =>
      rw [suspension_map_smash_mk, suspension_map_smash_mk] at h
      by_cases h1 : s = OnePoint.infty ∨ a = A.pt
      · have h2 := smash_mk_eq_pt_iff.2 h1
        exact h2.trans (hpt.1 (h.symm.trans (hpt.2 h2))).symm
      · obtain ⟨h2, h3⟩ := not_or.1 h1
        obtain ⟨h4, h5⟩ := (smash_mk_eq_iff h2 fun h6 ↦ h3 (hj (h6.trans (map j).2.symm))).1 h
        rw [h4, hj h5]

theorem isClosedEmbedding_suspension (hA : IsCompactT2 A) (hY : IsCompactT2 Y)
    (hj : IsClosedEmbedding (map j).1) :
    IsClosedEmbedding (map ((suspension (TrivialRep G n)).map j)).1 :=
  have := (hA.suspension n).compactSpace
  have := (hY.suspension n).t2Space
  (map ((suspension (TrivialRep G n)).map j)).1.continuous.isClosedEmbedding
    (suspension_map_injective hj.injective)

theorem ne_pt_of_isCollapse (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) {y : Y}
    (hy : y ∉ range (map j).1) : (map c).1 y ≠ Q.pt := fun h1 ↦ by
  rcases hc.eq_of_map_eq y Y.pt (h1.trans (map c).2.symm) with rfl | h2
  · exact hy ⟨A.pt, (map j).2⟩
  · exact hy h2.1

theorem isCollapse_suspension (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    IsCollapse (map ((suspension (TrivialRep G n)).map c)).1
      (range (map ((suspension (TrivialRep G n)).map j)).1)
        ((suspension (TrivialRep G n)).obj Q).pt := by
  have := (hY.suspension n).compactSpace
  have := (hQ.suspension n).t2Space
  refine isCollapse_of_compact (map ((suspension (TrivialRep G n)).map c)).1.continuous
    (fun z ↦ ?_) ?_ fun z z' h hz ↦ ?_
  · induction z using Smash.mk_induction with
    | h s q =>
      obtain ⟨y, rfl⟩ := hc.isQuotientMap.surjective q
      exact ⟨Smash.mk s y, rfl⟩
  · rintro _ ⟨z, rfl⟩
    induction z using Smash.mk_induction with
    | h s a =>
      rw [suspension_map_smash_mk, suspension_map_smash_mk, hc.map_eq _ ⟨a, rfl⟩]
      exact Smash.mk_right s
  · induction z using Smash.mk_induction with
    | h s y =>
      induction z' using Smash.mk_induction with
      | h s' y' =>
        have h1 : s ≠ OnePoint.infty := by
          rintro rfl
          exact hz ⟨((suspension (TrivialRep G n)).obj A).pt, (map _).2.trans
            (Smash.mk_left y).symm⟩
        have h2 : y ∉ range (map j).1 := by
          rintro ⟨a, rfl⟩
          exact hz ⟨Smash.mk s a, rfl⟩
        rw [suspension_map_smash_mk, suspension_map_smash_mk] at h
        obtain ⟨rfl, h3⟩ := (smash_mk_eq_iff h1 (ne_pt_of_isCollapse hc h2)).1 h
        rcases hc.eq_of_map_eq _ _ h3 with rfl | h4
        · rfl
        · exact absurd h4.1 h2

end Suspension

/-! ### Contractible spaces -/

section Contractible

/-- The identity of the pointed `G`-space `A` is null-homotopic. -/
def IsContractible (A : PointedGSpace.{v} G) : Prop := Homotopic (𝟙 A) (constHom A A)

protected theorem IsContractible.suspension {A : PointedGSpace.{v} G} (h : IsContractible A)
    (n : ℕ) :
    IsContractible ((suspension (TrivialRep G n)).obj A) := by
  have h1 := Homotopic.suspension_map (TrivialRep G n) h
  rw [CategoryTheory.Functor.map_id] at h1
  have h2 : (suspension (TrivialRep G n)).map (constHom A A) = constHom _ _ :=
    Smash.map_ext fun s _ ↦ Smash.mk_right s
  rwa [h2] at h1

/-- The cone on a pointed `G`-space is contractible. -/
theorem isContractible_cone_id (Q : PointedGSpace.{v} G) : IsContractible (cone (𝟙 Q)) := by
  refine cone_homotopic_of (𝟙 Q) (fun s x t ↦ conePoint (𝟙 Q) x (t * σ s))
    (fun s y ↦ conePoint (𝟙 Q) y (σ s)) ?_ ?_ (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ ↦ conePoint_pt _ _) ?_ (fun _ _ ↦ conePoint_pt _ _) ?_ ?_ ?_ ?_ ?_
  · have h1 : Continuous fun p : I × (Q × I) ↦ p.2.2 * σ p.1 :=
      (continuous_snd.comp continuous_snd).mul (continuous_symm.comp continuous_fst)
    exact (continuous_conePoint _).comp ((continuous_fst.comp continuous_snd).prodMk h1)
  · exact (continuous_conePoint _).comp
      (continuous_snd.prodMk (continuous_symm.comp continuous_fst))
  · intro s x
    rw [zero_mul]
    exact conePoint_zero _ _
  · intro s x
    rw [one_mul]
    rfl
  · intro x t
    rw [symm_zero, mul_one]
    rfl
  · intro x t
    rw [symm_one, mul_zero]
    exact conePoint_zero _ _
  · intro y
    rw [symm_zero]
    exact conePoint_one _ _
  · intro y
    rw [symm_one]
    exact conePoint_zero _ _

end Contractible

end PointedGSpace

section Exactness

variable {A Y Q : PointedGSpace.{v} G}

/-- The reduced group of a contractible compact space is zero. -/
theorem eq_zero_of_isContractible [CompactSpace A] (h : IsContractible A)
    (y : reducedContinuousK A) : y = 0 := by
  have h1 := LinearMap.congr_fun (reducedKMap_homotopic h) y
  rwa [reducedKMap_id, reducedKMap_constHom] at h1

variable [Finite G]

/-- The map `S¹ ∧ A → C(c)`, `t ∧ a ↦ [j(a), t]`, if `c j` is constant. -/
def lineToConeOf (j : A ⟶ Y) (c : Y ⟶ Q) (h : ∀ a, (map c).1 ((map j).1 a) = Q.pt) :
    (suspension (TrivialRep G 1)).obj A ⟶ cone c :=
  lineDesc A.smul_pt (cone c).smul_pt (fun t a ↦ conePoint c ((map j).1 a) t)
    ((continuous_conePoint c).comp (((map j).1.continuous.comp continuous_snd).prodMk
      continuous_fst))
    (fun g t a ↦ by rw [(map j).1.map_smul, smul_conePoint]) (fun _ ↦ conePoint_zero _ _)
    (fun a ↦ (conePoint_one c _).trans ((congrArg _ (h a)).trans (map (coneIncl c)).2))
    fun t ↦ by rw [(map j).2, conePoint_pt]

omit [Finite G] in
theorem lineToConeOf_mk (j : A ⟶ Y) (c : Y ⟶ Q) (h) (t : I) (a : A) :
    (map (lineToConeOf j c h)).1 (Smash.mk (lineCoord G t) a) = conePoint c ((map j).1 a) t := by
  unfold lineToConeOf
  exact lineDesc_mk _ _ _ _ _ _ _ _ t a

/-- **Collapse of a contractible subspace.** If the closed subspace `A` of the compact Hausdorff
space `Y` is contractible, then `K̃_G(Y/A) → K̃_G(Y)` is an isomorphism. -/
theorem bijective_reducedKMap_of_contractible (hA : IsCompactT2 A) (hY : IsCompactT2 Y)
    (hQ : IsCompactT2 Q) {j : A ⟶ Y} {c : Y ⟶ Q} (hj : IsClosedEmbedding (map j).1)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) (h : IsContractible A) :
    Function.Bijective (reducedKMap c) := by
  have hcj (a : A) : (map c).1 ((map j).1 a) = Q.pt := hc.map_eq _ ⟨a, rfl⟩
  constructor
  swap
  · intro y
    have := hA.compactSpace
    exact (exact_reducedKMap_collapse hY hj hc y).1 (eq_zero_of_isContractible h _)
  -- the reduced group of the mapping cone of `c` is zero
  let l := lineToConeOf j c hcj
  let p : cone c ⟶ cone (𝟙 Q) := coneMap c (𝟙 Q) c (𝟙 Q) rfl
  have hC := hY.cone hQ c
  have hC' := hQ.cone hQ (𝟙 Q)
  have hS := hA.suspension 1
  have hl : IsClosedEmbedding (map l).1 := by
    have := hS.compactSpace
    have := hC.t2Space
    refine (map l).1.continuous.isClosedEmbedding ?_
    have h1 : l ≫ coneToLine c = (suspension (TrivialRep G 1)).map j :=
      Smash.map_ext fun s a ↦ by
        obtain ⟨t, rfl⟩ := lineCoord_surjective s
        exact congrArg (map (coneToLine c)).1 (lineToConeOf_mk j c hcj t a)
    have h2 := suspension_map_injective (V := TrivialRep G 1) hj.injective
    rw [← h1] at h2
    exact Function.Injective.of_comp h2
  have hp : IsCollapse (map p).1 (range (map l).1) (cone (𝟙 Q)).pt := by
    have := hC.compactSpace
    have := hC'.t2Space
    have hmem (a : A) (t : I) : conePoint c ((map j).1 a) t ∈ range (map l).1 :=
      ⟨Smash.mk (lineCoord G t) a, lineToConeOf_mk j c hcj t a⟩
    have hA (z) (hz : z ∈ range (map l).1) : (map p).1 z = (cone (𝟙 Q)).pt := by
      obtain ⟨w, rfl⟩ := hz
      induction w using Smash.mk_induction with
      | h s a =>
        obtain ⟨t, rfl⟩ := lineCoord_surjective s
        refine (congrArg (map p).1 (lineToConeOf_mk j c hcj t a)).trans ?_
        exact (congrArg (conePoint (𝟙 Q) · t) (hcj a)).trans (conePoint_pt _ t)
    have hpt : (map (coneIncl c)).1 Q.pt ∈ range (map l).1 := by
      have h1 : conePoint c ((map j).1 A.pt) 0 = (map (coneIncl c)).1 Q.pt :=
        (conePoint_zero c _).trans (map (coneIncl c)).2.symm
      exact h1 ▸ hmem A.pt 0
    refine isCollapse_of_compact (map p).1.continuous (fun z ↦ ?_) hA fun z z' h hz ↦ ?_
    · rcases conePoint_or_coneIncl (𝟙 Q) z with ⟨q, t, -, -, -, rfl⟩ | ⟨q, rfl⟩
      · obtain ⟨y, rfl⟩ := hc.isQuotientMap.surjective q
        exact ⟨conePoint c y t, rfl⟩
      · exact ⟨(map (coneIncl c)).1 q, rfl⟩
    · rcases conePoint_or_coneIncl c z with ⟨y, t, -, h0, h1, rfl⟩ | ⟨q, rfl⟩
      · have hy : y ∉ range (map j).1 := by
          rintro ⟨a, rfl⟩
          exact hz (hmem a t)
        have hy' := ne_pt_of_isCollapse hc hy
        rcases conePoint_or_coneIncl c z' with ⟨y', t', -, -, -, rfl⟩ | ⟨q, rfl⟩
        · obtain ⟨h2, rfl⟩ := conePoint_inj_of_ne (𝟙 Q) hy' h0 h1 h
          rcases hc.eq_of_map_eq _ _ h2 with rfl | h3
          · rfl
          · exact absurd h3.1 hy
        · exact absurd h (conePoint_ne_coneIncl_of_ne (𝟙 Q) hy' h0 h1 q)
      · by_cases hz' : z' ∈ range (map l).1
        · have h1 : q = Q.pt := injective_map_coneIncl (𝟙 Q)
            ((h.trans (hA _ hz')).trans (map (coneIncl (𝟙 Q))).2.symm)
          exact absurd (h1 ▸ hpt) hz
        · rcases conePoint_or_coneIncl c z' with ⟨y', t', -, h0, h1, rfl⟩ | ⟨q', rfl⟩
          · have hy : y' ∉ range (map j).1 := by
              rintro ⟨a, rfl⟩
              exact hz' (hmem a t')
            exact absurd h.symm (conePoint_ne_coneIncl_of_ne (𝟙 Q)
              (ne_pt_of_isCollapse hc hy) h0 h1 q)
          · exact congrArg _ (injective_map_coneIncl (𝟙 Q) h)
  have hzero (z : reducedContinuousK (cone c)) : z = 0 := by
    have := hS.compactSpace
    have := hC'.compactSpace
    obtain ⟨w, rfl⟩ := (exact_reducedKMap_collapse hC hl hp z).1
      (eq_zero_of_isContractible (h.suspension 1) _)
    rw [eq_zero_of_isContractible (isContractible_cone_id Q) w, map_zero]
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z, rfl⟩ := (exact_coneIncl c hY hQ y).1 hy
  rw [hzero z, map_zero]

/-! ### The exact sequence of the mapping cone -/

/-- **Exactness of `K̃_G(S¹ ∧ X) → K̃_G(C(f)) → K̃_G(Y)`** for a pointed `G`-map `f : X → Y`. -/
theorem exact_coneToLine_coneIncl {X Y : PointedGSpace.{v} G} (hX : IsCompactT2 X)
    (hY : IsCompactT2 Y) (f : X ⟶ Y) :
    Function.Exact (reducedKMap (coneToLine f)) (reducedKMap (coneIncl f)) := by
  have hC := hX.cone hY f
  intro z
  constructor
  · intro hz
    have := hC.compactSpace
    obtain ⟨w, rfl⟩ := (exact_coneIncl (coneIncl f) hY hC z).1 hz
    refine ⟨reducedKMap (lineToCone f) w, ?_⟩
    rw [reducedKMap_homotopic (coneToLine_comp_lineToCone f), reducedKMap_comp]
    rfl
  · rintro ⟨z, rfl⟩
    rw [← LinearMap.comp_apply, ← reducedKMap_comp, coneIncl_comp_coneToLine, reducedKMap_constHom]
    rfl

/-- **Exactness of `K̃_G(S¹ ∧ Y) → K̃_G(S¹ ∧ X) → K̃_G(C(f))`** for a pointed `G`-map
`f : X → Y`. -/
theorem exact_line_coneToLine {X Y : PointedGSpace.{v} G} (hX : IsCompactT2 X)
    (hY : IsCompactT2 Y) (f : X ⟶ Y) :
    Function.Exact (reducedKMap ((suspension (TrivialRep G 1)).map f))
      (reducedKMap (coneToLine f)) := by
  have hC := hX.cone hY f
  have hL := hX.suspension 1
  have := hL.compactSpace
  have := hC.compactSpace
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := (exact_coneIncl (coneToLine f) hC hL z).1 hz
    refine ⟨reducedKMap (lineToCollapseCone f) w, ?_⟩
    rw [reducedKMap_homotopic (suspension_comp_lineToCollapseCone f), reducedKMap_comp]
    rfl
  · rintro ⟨z, rfl⟩
    have h : Homotopic (coneToLine f ≫ (suspension (TrivialRep G 1)).map f) (constHom _ _) := by
      refine homotopic_mk (fun p ↦ (MappingCone.coneShift X.smul_pt Y.smul_pt (map f) p.1).1 p.2)
        (MappingCone.continuous_coneShift X.smul_pt Y.smul_pt (map f)) (fun z ↦ ?_) (fun z ↦ ?_)
        (fun t g z ↦ (MappingCone.coneShift X.smul_pt Y.smul_pt (map f) t).1.map_smul g z)
        fun t ↦ (MappingCone.coneShift X.smul_pt Y.smul_pt (map f) t).2
      · exact congrArg (fun k : PointedEquivariantMap G (cone f)
          ((suspension (TrivialRep G 1)).obj Y)
          _ _ ↦ k.1 z) (MappingCone.coneShift_zero X.smul_pt Y.smul_pt (map f))
      · exact congrArg (fun k : PointedEquivariantMap G (cone f)
          ((suspension (TrivialRep G 1)).obj Y)
          _ _ ↦ k.1 z) (MappingCone.coneShift_one X.smul_pt Y.smul_pt (map f))
    rw [← LinearMap.comp_apply, ← reducedKMap_comp, reducedKMap_homotopic h, reducedKMap_constHom]
    rfl

/-! ### The connecting homomorphism -/

section Boundary

variable {j : A ⟶ Y} {c : Y ⟶ Q}

/-- The map `C(j) → Q` which collapses the cone, if `c j` is constant. -/
def coneToCofibre (j : A ⟶ Y) (c : Y ⟶ Q) (h : ∀ a, (map c).1 ((map j).1 a) = Q.pt) :
    cone j ⟶ Q :=
  MappingCone.desc A.smul_pt (map j) (fun _ _ ↦ Q.pt) (map c).1 (fun _ ↦ (map c).2.symm)
    (fun _ ↦ (map c).2.symm) (fun a ↦ (h a).symm) continuous_const (map c).1.continuous
    (fun g _ _ ↦ (Q.smul_pt g).symm) (map c).1.map_smul (map c).2

omit [Finite G] in
theorem coneIncl_comp_coneToCofibre (h : ∀ a, (map c).1 ((map j).1 a) = Q.pt) :
    coneIncl j ≫ coneToCofibre j c h = c := rfl

theorem bijective_coneToCofibre (hA : IsCompactT2 A) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    Function.Bijective (reducedKMap (coneToCofibre j c fun a ↦ hc.map_eq _ ⟨a, rfl⟩)) := by
  have hcj (a : A) : (map c).1 ((map j).1 a) = Q.pt := hc.map_eq _ ⟨a, rfl⟩
  have hD := hA.cone hA (𝟙 A)
  have hC := hA.cone hY j
  have := hD.compactSpace
  have := hC.compactSpace
  have := hC.t2Space
  have := hQ.t2Space
  let i : cone (𝟙 A) ⟶ cone j := coneMap (𝟙 A) j (𝟙 A) j rfl
  have hmem (a : A) (t : I) : conePoint j a t ∈ range (map i).1 := ⟨conePoint (𝟙 A) a t, rfl⟩
  have hmem' {y : Y} (hy : (map (coneIncl j)).1 y ∉ range (map i).1) : y ∉ range (map j).1 := by
    rintro ⟨a, rfl⟩
    exact hy ⟨(map (coneIncl (𝟙 A))).1 a, rfl⟩
  refine bijective_reducedKMap_of_contractible hD hC hQ (j := i) ?_ ?_ (isContractible_cone_id A)
  · refine (map i).1.continuous.isClosedEmbedding fun z z' h ↦ ?_
    rcases conePoint_or_coneIncl (𝟙 A) z with ⟨a, t, ha, h0, h1, rfl⟩ | ⟨a, rfl⟩
    · rcases conePoint_or_coneIncl (𝟙 A) z' with ⟨a', t', -, -, -, rfl⟩ | ⟨a', rfl⟩
      · obtain ⟨rfl, rfl⟩ := conePoint_inj_of_ne j ha h0 h1 h
        rfl
      · exact absurd h (conePoint_ne_coneIncl_of_ne j ha h0 h1 _)
    · rcases conePoint_or_coneIncl (𝟙 A) z' with ⟨a', t', ha, h0, h1, rfl⟩ | ⟨a', rfl⟩
      · exact absurd h.symm (conePoint_ne_coneIncl_of_ne j ha h0 h1 _)
      · exact congrArg _ (hj.injective (injective_map_coneIncl j h))
  · refine isCollapse_of_compact (map (coneToCofibre j c hcj)).1.continuous (fun q ↦ ?_) ?_
      fun z z' h hz ↦ ?_
    · obtain ⟨y, rfl⟩ := hc.isQuotientMap.surjective q
      exact ⟨(map (coneIncl j)).1 y, rfl⟩
    · rintro _ ⟨w, rfl⟩
      rcases conePoint_or_coneIncl (𝟙 A) w with ⟨a, t, -, -, -, rfl⟩ | ⟨a, rfl⟩
      exacts [rfl, hcj a]
    · rcases conePoint_or_coneIncl j z with ⟨a, t, -, -, -, rfl⟩ | ⟨y, rfl⟩
      · exact absurd (hmem a t) hz
      · have hy := hmem' hz
        rcases conePoint_or_coneIncl j z' with ⟨a, t, -, -, -, rfl⟩ | ⟨y', rfl⟩
        · exact absurd h (ne_pt_of_isCollapse hc hy)
        · rcases hc.eq_of_map_eq _ _ h with rfl | h3
          · rfl
          · exact absurd h3.1 hy

/-- **The connecting homomorphism** `K̃_G(S¹ ∧ A) → K̃_G(Q)` for a closed embedding `j : A → Y` and
the quotient `c : Y → Q`: the composite of the pullback along `C(j) → S¹ ∧ A` and the inverse of the
isomorphism `K̃_G(Q) → K̃_G(C(j))`. -/
def cofibreBoundary (hA : IsCompactT2 A) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    reducedContinuousK ((suspension (TrivialRep G 1)).obj A) →ₗ[repRing ℂ G]
      reducedContinuousK Q :=
  (LinearEquiv.ofBijective _ (bijective_coneToCofibre hA hY hQ hj hc)).symm.toLinearMap ∘ₗ
    reducedKMap (coneToLine j)

variable (hA : IsCompactT2 A) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
  (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

theorem reducedKMap_cofibreBoundary (z) :
    reducedKMap (coneToCofibre j c fun a ↦ hc.map_eq _ ⟨a, rfl⟩)
      (cofibreBoundary hA hY hQ hj hc z) = reducedKMap (coneToLine j) z :=
  (LinearEquiv.ofBijective _ (bijective_coneToCofibre hA hY hQ hj hc)).apply_symm_apply _

/-- The connecting homomorphism is characterized by its composite with the isomorphism
`K̃_G(Q) → K̃_G(C(j))`. -/
theorem cofibreBoundary_eq_iff (z) (w : reducedContinuousK Q) :
    cofibreBoundary hA hY hQ hj hc z = w ↔ reducedKMap (coneToLine j) z =
      reducedKMap (coneToCofibre j c fun a ↦ hc.map_eq _ ⟨a, rfl⟩) w := by
  rw [← reducedKMap_cofibreBoundary hA hY hQ hj hc,
    (bijective_coneToCofibre hA hY hQ hj hc).1.eq_iff]

/-- **Exactness of `K̃_G(S¹ ∧ A) → K̃_G(Y/A) → K̃_G(Y)`.** -/
theorem exact_cofibreBoundary_collapse :
    Function.Exact (cofibreBoundary hA hY hQ hj hc) (reducedKMap c) := by
  have h1 (w : reducedContinuousK Q) : reducedKMap (coneIncl j)
      (reducedKMap (coneToCofibre j c fun a ↦ hc.map_eq _ ⟨a, rfl⟩) w) = reducedKMap c w := by
    rw [← LinearMap.comp_apply, ← reducedKMap_comp, coneIncl_comp_coneToCofibre]
  intro w
  rw [← h1, exact_coneToLine_coneIncl hA hY j]
  exact exists_congr fun z ↦ (cofibreBoundary_eq_iff hA hY hQ hj hc z w).symm

/-- **Exactness of `K̃_G(S¹ ∧ Y) → K̃_G(S¹ ∧ A) → K̃_G(Y/A)`.** -/
theorem exact_line_cofibreBoundary :
    Function.Exact (reducedKMap ((suspension (TrivialRep G 1)).map j))
      (cofibreBoundary hA hY hQ hj hc) := by
  intro z
  rw [cofibreBoundary_eq_iff, map_zero]
  exact exact_line_coneToLine hA hY j z

/-- The connecting homomorphisms are natural. -/
theorem cofibreBoundary_natural {A' Y' Q' : PointedGSpace.{v} G} {j' : A' ⟶ Y'} {c' : Y' ⟶ Q'}
    (hA' : IsCompactT2 A') (hY' : IsCompactT2 Y') (hQ' : IsCompactT2 Q')
    (hj' : IsClosedEmbedding (map j').1) (hc' : IsCollapse (map c').1 (range (map j').1) Q'.pt)
    (α : A ⟶ A') (β : Y ⟶ Y') (γ : Q ⟶ Q') (h : α ≫ j' = j ≫ β) (h' : β ≫ c' = c ≫ γ) (z) :
    cofibreBoundary hA hY hQ hj hc (reducedKMap ((suspension (TrivialRep G 1)).map α) z) =
      reducedKMap γ (cofibreBoundary hA' hY' hQ' hj' hc' z) := by
  have h1 : coneMap j j' α β h ≫ coneToCofibre j' c' (fun a ↦ hc'.map_eq _ ⟨a, rfl⟩) =
      coneToCofibre j c (fun a ↦ hc.map_eq _ ⟨a, rfl⟩) ≫ γ :=
    cone_hom_ext _ (fun _ _ ↦ (map γ).2.symm) fun y ↦ congrArg (fun k ↦ (map k).1 y) h'
  rw [cofibreBoundary_eq_iff, ← LinearMap.comp_apply (reducedKMap _) (reducedKMap γ),
    ← reducedKMap_comp, ← h1, reducedKMap_comp, LinearMap.comp_apply, reducedKMap_cofibreBoundary,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← reducedKMap_comp, ← reducedKMap_comp,
    coneMap_comp_coneToLine]

end Boundary

end Exactness

end TopComb
