module

public import TopComb.KTheory.EquivariantProducts.ProductPeriodicity

/-!
# Products and connecting homomorphisms

Let `A → Y → Q` be a closed embedding of pointed compact Hausdorff `G`-spaces and its quotient, for
a finite group `G`, and let `δ : K̃_G^{-n-1}(A) → K̃_G^{-n}(Q)` be the connecting homomorphism. For
a further pointed compact Hausdorff `G`-space `Z` there are the sequences `Z ∧ A → Z ∧ Y → Z ∧ Q`
and `A ∧ Z → Y ∧ Z → Q ∧ Z` of the same kind. The products satisfy

* `δ(z · a) = z · δ(a)` for `z ∈ K̃_G^{-m}(Z)`, `a ∈ K̃_G^{-n-1}(A)`
  (`TopComb.pointedBoundary_degreeMul_right`),
* `δ(a · z) = (-1)ⁿ δ(a) · z` for `a ∈ K̃_G^{-m-1}(A)`, `z ∈ K̃_G^{-n}(Z)`
  (`TopComb.pointedBoundary_degreeMul_left`).

The signs depend on the convention that the coordinate of the cone is the last coordinate of
`Sⁿ⁺¹`: the homomorphism `δ` acts from the right.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set OnePoint unitInterval

universe u v u₁

namespace TopComb

open BurnsideRing PointedGSpace EquivariantStable EquivariantThom

variable {G : Type u} [Group G]

/-! ### Mapping cones and smash products -/

section Cone

variable (Z : PointedGSpace.{v} G) {A Y Q : PointedGSpace.{v} G}

/-- The map `Z ∧ A → Z ∧ C(j)`, `z ∧ a ↦ z ∧ [a, t]`, for a parameter `t`. -/
def smashConeSlice (j : A ⟶ Y) (w : Z.smash A) (t : I) : Z.smash (cone j) :=
  (map (smashHom (𝟙 Z) (coneSlice j (conePoint_pt j) t))).1 w

theorem smashConeSlice_smk (j : A ⟶ Y) (z : Z) (a : A) (t : I) :
    smashConeSlice Z j (smk z a) t = smk z (conePoint j a t) := rfl

theorem continuous_smashConeSlice (j : A ⟶ Y) :
    Continuous fun p : Z.smash A × I ↦ smashConeSlice Z j p.1 p.2 := by
  have h : Continuous fun p : I × (Z × A) ↦
      (smk p.2.1 (conePoint j p.2.2 p.1) : Z.smash (cone j)) :=
    Collapse.continuous_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_conePoint j).comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
  have h1 : Continuous fun p : I × Z.smash A ↦ smashConeSlice Z j p.2 p.1 :=
    Smash.continuous_prod (S := Z) (Z := A) (W := I) (C := Z.smash (cone j)) (F := fun p ↦
      smashConeSlice Z j p.2 p.1) h
  have h2 : Continuous (fun p ↦ (p.2, p.1) : Z.smash A × I → I × Z.smash A) :=
    continuous_snd.prodMk continuous_fst
  have h3 := h1.comp' h2
  dsimp only at h3
  exact h3

/-- The map `C(id ∧ j) → Z ∧ C(j)`, `[z ∧ a, t] ↦ z ∧ [a, t]`. -/
def smashConeHom (j : A ⟶ Y) : cone (smashHom (𝟙 Z) j) ⟶ Z.smash (cone j) :=
  MappingCone.desc (Z.smash A).smul_pt (map (smashHom (𝟙 Z) j)) (smashConeSlice Z j)
    (map (smashHom (𝟙 Z) (coneIncl j))).1
    (fun w ↦ by
      refine Eq.trans ?_ (map (smashHom (𝟙 Z) (coneIncl j))).2.symm
      obtain ⟨z, a, rfl⟩ := smk_surjective w
      exact (congrArg (smk z) (conePoint_zero j a)).trans (Smash.mk_right z))
    (fun t ↦ (map (smashHom (𝟙 Z) (coneSlice j (conePoint_pt j) t))).2.trans
      (map (smashHom (𝟙 Z) (coneIncl j))).2.symm)
    (fun w ↦ by
      obtain ⟨z, a, rfl⟩ := smk_surjective w
      exact congrArg (smk z) (conePoint_one j a))
    (continuous_smashConeSlice Z j) (map (smashHom (𝟙 Z) (coneIncl j))).1.continuous
    (fun g w t ↦ (map (smashHom (𝟙 Z) (coneSlice j (conePoint_pt j) t))).1.map_smul g w)
    (map (smashHom (𝟙 Z) (coneIncl j))).1.map_smul
    (map (smashHom (𝟙 Z) (coneIncl j))).2

theorem smashConeHom_comp_coneToCofibre {j : A ⟶ Y} {c : Y ⟶ Q}
    (h : ∀ a, (map c).1 ((map j).1 a) = Q.pt)
    (h' : ∀ w, (map (smashHom (𝟙 Z) c)).1 ((map (smashHom (𝟙 Z) j)).1 w) = (Z.smash Q).pt) :
    smashConeHom Z j ≫ smashHom (𝟙 Z) (coneToCofibre j c h) =
      coneToCofibre (smashHom (𝟙 Z) j) (smashHom (𝟙 Z) c) h' := by
  refine cone_hom_ext _ (fun w t ↦ ?_) fun w ↦ ?_
  · obtain ⟨z, a, rfl⟩ := smk_surjective w
    exact Smash.mk_right z
  · obtain ⟨z, y, rfl⟩ := smk_surjective w
    rfl

/-- The exchange `S¹ ∧ (Z ∧ A) → Z ∧ (S¹ ∧ A)`. -/
def lineSmashExchange (A : PointedGSpace.{v} G) :
    (suspension (TrivialRep G 1)).obj (Z.smash A) ⟶
      Z.smash ((suspension (TrivialRep G 1)).obj A) :=
  exchange (trivialSphere G 1) Z A

theorem smashConeHom_comp_coneToLine (j : A ⟶ Y) :
    smashConeHom Z j ≫ smashHom (𝟙 Z) (coneToLine j) =
      coneToLine (smashHom (𝟙 Z) j) ≫ lineSmashExchange Z A := by
  refine cone_hom_ext _ (fun w t ↦ ?_) fun w ↦ ?_
  · obtain ⟨z, a, rfl⟩ := smk_surjective w
    rfl
  · refine Eq.trans ?_ (map (lineSmashExchange Z A)).2.symm
    obtain ⟨z, y, rfl⟩ := smk_surjective w
    exact Smash.mk_right z

end Cone

/-! ### Exchanging the factors -/

section Swap

variable (Z : PointedGSpace.{v} G) {A Y Q : PointedGSpace.{v} G} {j : A ⟶ Y} {c : Y ⟶ Q}

theorem swapHom_naturality {X X' : PointedGSpace.{v} G} (f : A ⟶ Y) (g : X ⟶ X') :
    smashHom f g ≫ swapHom Y X' = swapHom A X ≫ smashHom g f := smash_morphism_ext fun _ _ ↦ rfl

/-- The exchange `A ∧ B → B ∧ A` as a homeomorphism. -/
def swapHomeomorph (A B : PointedGSpace.{v} G) : A.smash B ≃ₜ B.smash A where
  toFun := (map (swapHom A B)).1
  invFun := (map (swapHom B A)).1
  left_inv z := by
    obtain ⟨a, b, rfl⟩ := smk_surjective z
    rfl
  right_inv z := by
    obtain ⟨a, b, rfl⟩ := smk_surjective z
    rfl
  continuous_toFun := (map (swapHom A B)).1.continuous
  continuous_invFun := (map (swapHom B A)).1.continuous

theorem coe_smashHom_id_right (f : A ⟶ Y) : ⇑(map (smashHom f (𝟙 Z))).1 =
    swapHomeomorph Z Y ∘ (map (smashHom (𝟙 Z) f)).1 ∘ swapHomeomorph A Z := by
  funext w
  obtain ⟨a, z, rfl⟩ := smk_surjective w
  rfl

theorem isClosedEmbedding_smash_right (hZ : IsCompactT2 Z) (hA : IsCompactT2 A)
    (hY : IsCompactT2 Y) (hj : IsClosedEmbedding (map j).1) :
    IsClosedEmbedding (map (smashHom j (𝟙 Z))).1 := by
  rw [coe_smashHom_id_right]
  exact (swapHomeomorph Z Y).isClosedEmbedding.comp
    ((isClosedEmbedding_smash Z hZ hA hY hj).comp (swapHomeomorph A Z).isClosedEmbedding)

theorem isCollapse_smash_right (hZ : IsCompactT2 Z) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    IsCollapse (map (smashHom c (𝟙 Z))).1 (range (map (smashHom j (𝟙 Z))).1) (Q.smash Z).pt := by
  have h := isCollapse_smash Z hZ hY hQ hc
  have hr (w : Y.smash Z) : w ∈ range (map (smashHom j (𝟙 Z))).1 ↔
      swapHomeomorph Y Z w ∈ range (map (smashHom (𝟙 Z) j)).1 := by
    rw [coe_smashHom_id_right]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ((swapHomeomorph Z Y).left_inv _).symm⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, rfl⟩ := (swapHomeomorph A Z).surjective a
      exact ⟨b, (congrArg (swapHomeomorph Z Y) ha).trans ((swapHomeomorph Y Z).left_inv w)⟩
  constructor
  · rw [coe_smashHom_id_right]
    exact (swapHomeomorph Z Q).isQuotientMap.comp
      (h.isQuotientMap.comp (swapHomeomorph Y Z).isQuotientMap)
  · intro w hw
    rw [coe_smashHom_id_right]
    exact (congrArg (swapHomeomorph Z Q) (h.map_eq _ ((hr w).1 hw))).trans (map (swapHom Z Q)).2
  · intro w w' hw
    rw [coe_smashHom_id_right] at hw
    rcases h.eq_of_map_eq _ _ ((swapHomeomorph Z Q).injective hw) with h1 | ⟨h1, h2⟩
    · exact .inl ((swapHomeomorph Y Z).injective h1)
    · exact .inr ⟨(hr w).2 h1, (hr w').2 h2⟩

end Swap

/-! ### The connecting homomorphism of the reduced groups -/

section Boundary

variable [Finite G]

/-- The connecting homomorphism of `Z ∧ A → Z ∧ Y → Z ∧ Q` maps the product `z ⊠ a` to
`z ⊠ δ(a)`. -/
theorem cofibreBoundary_smashK {Z A Y Q : PointedGSpace.{v} G} (hZ : IsCompactT2 Z) {j : A ⟶ Y}
    {c : Y ⟶ Q} (hA : IsCompactT2 A) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)
    (z) (a) :
    cofibreBoundary (hZ.smash hA) (hZ.smash hY) (hZ.smash hQ)
        (isClosedEmbedding_smash Z hZ hA hY hj) (isCollapse_smash Z hZ hY hQ hc)
        (reducedKMap (lineSmashExchange Z A) (smashK hZ (hA.suspension 1) z a)) =
      smashK hZ hQ z (cofibreBoundary hA hY hQ hj hc a) := by
  rw [cofibreBoundary_eq_iff, reducedKMap_comp_apply, ← smashConeHom_comp_coneToLine,
    ← smashConeHom_comp_coneToCofibre Z (fun a ↦ hc.map_eq _ ⟨a, rfl⟩), ← reducedKMap_comp_apply,
    ← reducedKMap_comp_apply]
  congr 1
  rw [reducedKMap_smashK hZ (hA.cone hY j) hZ (hA.suspension 1),
    reducedKMap_smashK hZ (hA.cone hY j) hZ hQ, reducedKMap_cofibreBoundary]

theorem pointedBoundary_apply (n : ℕ) {A Y Q : PointedGSpace.{v} G} {j : A ⟶ Y} {c : Y ⟶ Q}
    (hA : IsCompactT2 A) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) (z) :
    pointedBoundary n hA hY hQ hj hc z = cofibreBoundary (hA.suspension n) (hY.suspension n)
      (hQ.suspension n) (isClosedEmbedding_suspension n hA hY hj) (isCollapse_suspension n hY hQ hc)
        (lineSuspensionK n A z) := rfl

/-- The connecting homomorphisms in the degree `-n` are natural. -/
theorem pointedBoundary_natural (n : ℕ) {A Y Q A' Y' Q' : PointedGSpace.{v} G} {j : A ⟶ Y}
    {c : Y ⟶ Q} {j' : A' ⟶ Y'} {c' : Y' ⟶ Q'} (hA : IsCompactT2 A) (hY : IsCompactT2 Y)
    (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) (hA' : IsCompactT2 A')
    (hY' : IsCompactT2 Y') (hQ' : IsCompactT2 Q') (hj' : IsClosedEmbedding (map j').1)
    (hc' : IsCollapse (map c').1 (range (map j').1) Q'.pt) (α : A ⟶ A') (β : Y ⟶ Y') (γ : Q ⟶ Q')
    (h : α ≫ j' = j ≫ β) (h' : β ≫ c' = c ≫ γ) (z) :
    pointedBoundary n hA hY hQ hj hc
        (reducedKMap ((suspension (TrivialRep G (n + 1))).map α) z) =
      reducedKMap ((suspension (TrivialRep G n)).map γ)
        (pointedBoundary n hA' hY' hQ' hj' hc' z) := by
  rw [pointedBoundary_apply, pointedBoundary_apply, lineSuspensionK_natural]
  exact cofibreBoundary_natural _ _ _ _ _ _ _ _ _ _ _ ((suspension (TrivialRep G n)).map β) _
    (by rw [← Functor.map_comp, ← Functor.map_comp, h])
    (by rw [← Functor.map_comp, ← Functor.map_comp, h']) _

variable {m n k : ℕ} (h : m + n = k) {Z A Y Q : PointedGSpace.{u} G} (hZ : IsCompactT2 Z)
  {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
  (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

omit [Finite G] [Group G] in
theorem trivialSum'_joinCoord (h' : m + (n + 1) = k + 1) (l : TrivialRep G 1) (s : TrivialRep G m)
    (t : TrivialRep G n) : trivialSum' G k (l, joinCoord G h (s, t)) =
      joinCoord G h' (s, trivialSum' G n (l, t)) := by
  have h1 (n : ℕ) (l : TrivialRep G 1) (t : TrivialRep G n) :
      trivialSum' G n (l, t) = joinCoord G rfl (t, l) := by
    funext i
    rfl
  rw [h1, h1]
  exact joinCoord_assoc _ _ _ _ _ _ _

omit [Finite G] in
theorem lineSuspension_comp_shuffleHom (h' : m + (n + 1) = k + 1) (Z A : PointedGSpace.{u} G) :
    lineSuspension k (Z.smash A) ≫ shuffleHom h' Z A =
      ((suspension (TrivialRep G 1)).map (shuffleHom h Z A) ≫
        lineSmashExchange ((suspension (TrivialRep G m)).obj Z)
          ((suspension (TrivialRep G n)).obj A)) ≫
        smashHom (𝟙 _) (lineSuspension n A) := by
  refine smash_ext fun l w ↦ ?_
  obtain ⟨w, v, rfl⟩ := smk_surjective (A := trivialSphere G k) w
  obtain ⟨s, t, rfl⟩ := exists_eq_sphereAdd h w
  obtain ⟨z, a, rfl⟩ := smk_surjective v
  have f1 : (lineSuspension k (Z.smash A)).1 (Smash.mk l (Smash.mk (sphereAdd (joinCoord G h)
      (s, t)) (smk z a))) = Smash.mk (sphereAdd (joinCoord G h') (s, sphereAdd (trivialSum' G n)
        (l, t))) (smk z a) := by
    refine (lineSuspension_mk k (Z.smash A) l _ (smk z a)).trans ?_
    refine congrArg (Smash.mk · (smk z a)) ?_
    cases l with
    | infty => cases s <;> rfl
    | coe l =>
      cases s with
      | infty => rfl
      | coe s =>
        cases t with
        | infty => rfl
        | coe t => exact congrArg OnePoint.some (trivialSum'_joinCoord h h' l s t)
  have f2 := comp_eq_of_eq _ _ f1 (shuffleHom_mk h' Z A s _ z a)
  have f3 := comp_eq_of_eq _ (lineSmashExchange ((suspension (TrivialRep G m)).obj Z)
    ((suspension (TrivialRep G n)).obj A)) (suspension_map_mk (A := TrivialRep G 1)
      (shuffleHom h Z A) l (shuffleHom_mk h Z A s t z a)) rfl
  exact f2.trans (comp_eq_of_eq _ (smashHom (𝟙 _) (lineSuspension n A)) f3
    (congrArg (smk (A := (suspension (TrivialRep G m)).obj Z) (Smash.mk s z))
      (lineSuspension_mk n A l t a))).symm

/-- The product `z · a` as an element of `K̃_G(S¹ ∧ (Sᵏ ∧ (Z ∧ A)))`. -/
theorem lineSuspensionK_degreeMul (h' : m + (n + 1) = k + 1) (z) (a) :
    lineSuspensionK k (Z.smash A) (degreeMul h' hZ hA z a) =
      reducedKMap ((suspension (TrivialRep G 1)).map (shuffleHom h Z A))
        (reducedKMap (lineSmashExchange ((suspension (TrivialRep G m)).obj Z)
          ((suspension (TrivialRep G n)).obj A)) (smashK (hZ.suspension m)
            ((hA.suspension n).suspension 1) z (lineSuspensionK n A a))) := by
  have e3 := reducedKMap_smashK (hZ.suspension m) ((hA.suspension n).suspension 1)
    (hZ.suspension m) (hA.suspension (n + 1)) (𝟙 _) (lineSuspension n A) z a
  rw [reducedKMap_id] at e3
  refine Eq.trans ?_ (congrArg (fun w ↦ reducedKMap _ (reducedKMap _ w)) e3)
  refine (reducedKMap_comp_apply (lineSuspension k (Z.smash A)) (shuffleHom h' Z A) _).trans ?_
  rw [lineSuspension_comp_shuffleHom h h']
  refine (reducedKMap_comp_apply _ _ _).symm.trans ?_
  exact (reducedKMap_comp_apply _ _ _).symm

omit [Finite G] in
theorem shuffleHom_naturality_right (f : A ⟶ Y) :
    shuffleHom h Z A ≫ smashHom (𝟙 _) ((suspension (TrivialRep G n)).map f) =
      (suspension (TrivialRep G k)).map (smashHom (𝟙 Z) f) ≫ shuffleHom h Z Y := by
  rw [shuffleHom_naturality, CategoryTheory.Functor.map_id]

/-- **The connecting homomorphism and products, second factor**: `δ(z · a) = z · δ(a)` for
`z ∈ K̃_G^{-m}(Z)` and `a ∈ K̃_G^{-n-1}(A)`. -/
theorem pointedBoundary_degreeMul_right (h' : m + (n + 1) = k + 1) (z) (a) :
    pointedBoundary k (hZ.smash hA) (hZ.smash hY) (hZ.smash hQ)
        (isClosedEmbedding_smash Z hZ hA hY hj) (isCollapse_smash Z hZ hY hQ hc)
        (degreeMul h' hZ hA z a) =
      degreeMul h hZ hQ z (pointedBoundary n hA hY hQ hj hc a) := by
  have hZm := hZ.suspension m
  rw [pointedBoundary_apply, pointedBoundary_apply, lineSuspensionK_degreeMul h hZ hA,
    degreeMul_apply, ← cofibreBoundary_smashK hZm]
  exact cofibreBoundary_natural _ _ _ _ _ _ _ _ _ _ _ (shuffleHom h Z Y) (shuffleHom h Z Q)
    (shuffleHom_naturality_right h j) (shuffleHom_naturality_right h c) _

/-- **The connecting homomorphism and products, first factor**: `δ(a · z) = (-1)ⁿ δ(a) · z` for
`a ∈ K̃_G^{-m-1}(A)` and `z ∈ K̃_G^{-n}(Z)`. -/
theorem pointedBoundary_degreeMul_left (h' : m + 1 + n = k + 1) (a) (z) :
    pointedBoundary k (hA.smash hZ) (hY.smash hZ) (hQ.smash hZ)
        (isClosedEmbedding_smash_right Z hZ hA hY hj) (isCollapse_smash_right Z hZ hY hQ hc)
        (degreeMul h' hA hZ a z) =
      ((-1) ^ n : ℤ) • degreeMul h hQ hZ (pointedBoundary m hA hY hQ hj hc a) z := by
  rw [degreeMul_eq_swap h' (by omega) hA hZ, degreeMul_eq_swap h (by omega) hQ hZ, map_zsmul,
    pointedBoundary_natural k _ _ _ _ _ (hZ.smash hA) (hZ.smash hY) (hZ.smash hQ)
      (isClosedEmbedding_smash Z hZ hA hY hj) (isCollapse_smash Z hZ hY hQ hc) (swapHom A Z)
        (swapHom Y Z) (swapHom Q Z) (swapHom_naturality _ _).symm (swapHom_naturality _ _).symm,
    pointedBoundary_degreeMul_right (by omega : n + m = k) hZ hA hY hQ hj hc, smul_smul, ← pow_add]
  congr 2
  ring

end Boundary

end TopComb
