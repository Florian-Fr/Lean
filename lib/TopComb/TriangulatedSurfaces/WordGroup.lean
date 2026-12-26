module

public import TopComb.TriangulatedSurfaces.CellModel
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph

/-!
# The fundamental group and the Euler characteristic of a polygon with one vertex

Let `x` be a word in the letters `s ∈ S` and their inverses that contains every letter, and suppose
that all corners of the polygon with the word `x` are glued to one point.

* `TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_mulEquiv`: **the fundamental group is the
  group with the generators `S` and the only relator `x`.** This well-known consequence of the
  theorem of Seifert and van Kampen is in A. Hatcher, *Algebraic Topology*, Cambridge University
  Press, 2002, Section 1.2.
* `TopComb.TriangulatedSurfaces.finiteCWType_nameWord`,
  `TopComb.TriangulatedSurfaces.eulerChar_nameWord`: the polygon has the homotopy type of a finite
  CW complex, and its Euler characteristic is `2 - |S|`.
* `TopComb.TriangulatedSurfaces.nonempty_presentedGroup_mulEquiv`: an isomorphism of free groups
  that maps `r` to `r'` or to its inverse gives an isomorphism of the groups with the only relators
  `r` and `r'`.
-/

@[expose] public section

open Set Topology Function TopComb.Surface TauCeti unitInterval

noncomputable section

namespace TopComb.TriangulatedSurfaces

/-! ### Groups with one relator -/

/-- Isomorphisms of groups with one relator. -/
theorem nonempty_presentedGroup_mulEquiv {S T : Type*} (e : FreeGroup S ≃* FreeGroup T)
    {r : FreeGroup S} {r' : FreeGroup T} (h : e r = r' ∨ e r = r'⁻¹) :
    Nonempty (PresentedGroup {r} ≃* PresentedGroup {r'}) := by
  refine ⟨QuotientGroup.congr _ _ e ?_⟩
  rw [Subgroup.map_normalClosure _ _ e.surjective, image_singleton]
  rcases h with h | h
  · exact congrArg (fun g => Subgroup.normalClosure {g}) h
  · refine (congrArg (fun g => Subgroup.normalClosure {g}) h).trans (le_antisymm ?_ ?_)
    · refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
      exact inv_mem (Subgroup.subset_normalClosure rfl)
    · refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
      rw [SetLike.mem_coe, ← inv_mem_iff]
      exact Subgroup.subset_normalClosure rfl

theorem lift_inv_comp_lift_inv (S : Type*) :
    (FreeGroup.lift fun s : S => (FreeGroup.of s)⁻¹ : FreeGroup S →* FreeGroup S).comp
      (FreeGroup.lift fun s : S => (FreeGroup.of s)⁻¹ : FreeGroup S →* FreeGroup S) =
        MonoidHom.id (FreeGroup S) := by
  refine FreeGroup.ext_hom _ _ fun s => ?_
  simp

/-- The automorphism of a free group that maps every generator to its inverse. -/
def invertGenerators (S : Type*) : FreeGroup S ≃* FreeGroup S :=
  MonoidHom.toMulEquiv _ _ (lift_inv_comp_lift_inv S) (lift_inv_comp_lift_inv S)

theorem invertGenerators_mk {S : Type*} (x : List (S × Bool)) :
    invertGenerators S (FreeGroup.mk x) = FreeGroup.mk (x.map fun p => (p.1, !p.2)) := by
  induction x with
  | nil => exact map_one _
  | cons p x ih =>
    have h1 : FreeGroup.mk (p :: x) = FreeGroup.mk [p] * FreeGroup.mk x := by
      rw [FreeGroup.mul_mk]
      rfl
    have h2 : invertGenerators S (FreeGroup.mk [p]) = FreeGroup.mk [(p.1, !p.2)] := by
      obtain ⟨s, b⟩ := p
      change FreeGroup.lift (fun s : S => (FreeGroup.of s)⁻¹) (FreeGroup.mk [(s, b)]) = _
      rw [FreeGroup.lift_mk]
      cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    rw [h1, map_mul, h2, ih, FreeGroup.mul_mk]
    rfl

theorem invertGenerators_mk_reverse {S : Type*} (x : List (S × Bool)) :
    invertGenerators S (FreeGroup.mk x.reverse) = (FreeGroup.mk x)⁻¹ := by
  rw [invertGenerators_mk, FreeGroup.inv_mk, FreeGroup.invRev, List.map_reverse]

/-! ### Spaces with the same relators -/

/-- Two families of loops with the same normal closure give spaces with isomorphic fundamental
groups when `2`-cells are attached along them. -/
theorem nonempty_mulEquiv_twoCellAttachment {X ι κ : Type} [TopologicalSpace X] {p : X}
    (γ : ι → Path p p) (δ : κ → Path p p)
    (h1 : ∀ i, ((γ i).map (TwoCellAttachment.incl δ).continuous).Homotopic (Path.refl _))
    (h2 : ∀ i, ((δ i).map (TwoCellAttachment.incl γ).continuous).Homotopic (Path.refl _)) :
    Nonempty (FundamentalGroup (TwoCellAttachment γ) (TwoCellAttachment.incl γ p) ≃*
      FundamentalGroup (TwoCellAttachment δ) (TwoCellAttachment.incl δ p)) := by
  have key : ∀ {α β : Type} (γ : α → Path p p) (δ : β → Path p p)
      (f : C(TwoCellAttachment γ, TwoCellAttachment δ))
      (g : C(TwoCellAttachment δ, TwoCellAttachment γ))
      (hf : f.comp (TwoCellAttachment.incl γ) = TwoCellAttachment.incl δ)
      (hg : g.comp (TwoCellAttachment.incl δ) = TwoCellAttachment.incl γ),
      (FundamentalGroup.mapOfEq g (DFunLike.congr_fun hg p)).comp
        (FundamentalGroup.mapOfEq f (DFunLike.congr_fun hf p)) = MonoidHom.id _ := by
    intro α β γ δ f g hf hg
    refine MonoidHom.ext fun a => ?_
    obtain ⟨b, rfl⟩ := TwoCellAttachment.surjective_map_incl (γ := γ) a
    rw [← FundamentalGroup.mapOfEq_rfl, MonoidHom.comp_apply, MonoidHom.id_apply,
      FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq hf rfl (DFunLike.congr_fun hf p) rfl,
      FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq hg rfl (DFunLike.congr_fun hg p) rfl]
  obtain ⟨f, hf⟩ := (TwoCellAttachment.exists_comp_incl_eq_iff (TwoCellAttachment.incl δ)).2 h1
  obtain ⟨g, hg⟩ := (TwoCellAttachment.exists_comp_incl_eq_iff (TwoCellAttachment.incl γ)).2 h2
  exact ⟨MonoidHom.toMulEquiv _ _ (key γ δ f g hf hg) (key δ γ g f hg hf)⟩

/-! ### The class of the loop of a word -/

section Class

variable {S : Type} {x : List (S × Bool)}

theorem fromPath_trans {X : Type} [TopologicalSpace X] {p : X} (γ δ : Path p p) :
    FundamentalGroup.fromPath (.mk (γ.trans δ)) =
      FundamentalGroup.fromPath (.mk δ) * FundamentalGroup.fromPath (.mk γ) := rfl

theorem fromPath_symm {X : Type} [TopologicalSpace X] {p : X} (γ : Path p p) :
    FundamentalGroup.fromPath (.mk γ.symm) = (FundamentalGroup.fromPath (.mk γ))⁻¹ := rfl

theorem fromPath_eq_of_homotopic {X : Type} [TopologicalSpace X] {p : X} {γ δ : Path p p}
    (h : γ.Homotopic δ) :
    FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk δ) :=
  congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h)

/-- The loop around the circle of the letter `p.1`, in the direction of the exponent `p.2`. -/
def signedLoop (p : S × Bool) :
    Path (WedgeSum.base fun _ : S => (1 : Circle)) (WedgeSum.base _) where
  toFun τ := WedgeSum.incl _ p.1 (Circle.exp (2 * Real.pi * flipParam (!p.2) τ))
  continuous_toFun := by
    refine (WedgeSum.incl _ _).continuous.comp (Circle.exp.continuous.comp
      (continuous_const.mul ?_))
    unfold flipParam
    split_ifs <;> fun_prop
  source' := incl_exp_flipParam _ _ (.inl rfl)
  target' := incl_exp_flipParam _ _ (.inr rfl)

theorem class_signedLoop (p : S × Bool) :
    WedgeSum.circleFundamentalGroupMulEquiv S (FundamentalGroup.fromPath (.mk (signedLoop p))) =
      FreeGroup.mk [p] := by
  obtain ⟨s, b⟩ := p
  have h1 : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (.mk (signedLoop (s, true)))) = FreeGroup.mk [(s, true)] := by
    refine Eq.trans ?_ (WedgeSum.circleFundamentalGroupMulEquiv_expLoop s)
    rw [FundamentalGroup.mapOfEq_apply]
    refine congrArg (WedgeSum.circleFundamentalGroupMulEquiv S) (congrArg FundamentalGroup.fromPath
      (congrArg Path.Homotopic.Quotient.mk (?_ : _ = (Circle.expLoop.map
        (WedgeSum.incl _ s).continuous).cast (WedgeSum.incl_apply_self s).symm
          (WedgeSum.incl_apply_self s).symm)))
    ext τ
    simp [signedLoop]
  cases b
  · have h2 : signedLoop (s, false) = (signedLoop (s, true)).symm := by
      ext τ
      simp [signedLoop, Path.symm]
    rw [h2, fromPath_symm, map_inv, h1]
    simp [FreeGroup.inv_mk, FreeGroup.invRev]
  · exact h1

theorem homotopic_subpath_trans {X : Type} [TopologicalSpace X] {p q r a b : X} (γ : Path a b)
    {t₀ t₁ t₂ : I} (h0 : p = γ t₀) (h1 : q = γ t₁) (h2 : r = γ t₂) :
    (((γ.subpath t₀ t₁).cast h0 h1).trans ((γ.subpath t₁ t₂).cast h1 h2)).Homotopic
      ((γ.subpath t₀ t₂).cast h0 h2) := by
  subst h0 h1 h2
  exact Path.Homotopic.subpath_trans_subpath γ t₀ t₁ t₂

/-- The point `k / m` of the interval. -/
def node (m : ℕ) (k : ℕ) (h : k ≤ m) : I :=
  ⟨k / m, by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

theorem letterLoop_node (hx : 0 < x.length) {k : ℕ} (h : k ≤ x.length) :
    letterLoop hx (node x.length k h) = WedgeSum.base _ := by
  rcases h.lt_or_eq with h1 | rfl
  · have h2 : node x.length k h = subdivision x.length (⟨k, h1⟩, 0) :=
      Subtype.ext (by simp [node, subdivision])
    rw [h2, letterLoop_subdivision]
    exact incl_exp_flipParam _ _ (.inl rfl)
  · have h2 : node x.length x.length h = 1 := Subtype.ext (by
      have : (x.length : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      simp [node, this])
    rw [h2, Path.target]

theorem class_letterLoop_aux (hx : 0 < x.length) (k : ℕ) (h : k ≤ x.length) :
    WedgeSum.circleFundamentalGroupMulEquiv S (FundamentalGroup.fromPath (.mk
      (((letterLoop hx).subpath (node x.length 0 hx.le) (node x.length k h)).cast
        (letterLoop_node hx _).symm (letterLoop_node hx _).symm))) =
      FreeGroup.mk (x.take k).reverse := by
  induction k with
  | zero =>
    have h1 : ((letterLoop hx).subpath (node x.length 0 hx.le) (node x.length 0 h)).cast
        (letterLoop_node hx _).symm (letterLoop_node hx _).symm = Path.refl _ := by
      ext τ
      change (letterLoop hx).subpath _ _ τ = _
      rw [Path.subpath_self]
      exact letterLoop_node hx _
    rw [h1]
    exact map_one _
  | succ k ih =>
    have hk : k ≤ x.length := by omega
    rw [← fromPath_eq_of_homotopic (homotopic_subpath_trans (letterLoop hx)
      (letterLoop_node hx hx.le).symm (letterLoop_node hx hk).symm (letterLoop_node hx h).symm),
      fromPath_trans, map_mul, ih hk]
    have h1 : ((letterLoop hx).subpath (node x.length k hk) (node x.length (k + 1) h)).cast
        (letterLoop_node hx _).symm (letterLoop_node hx _).symm = signedLoop (x[k]) := by
      ext τ
      change letterLoop hx (Icc.convexComb _ _ τ) = _
      have h2 : Icc.convexComb (node x.length k hk) (node x.length (k + 1) h) τ =
          subdivision x.length (⟨k, h⟩, τ) := Subtype.ext (by
        have : (x.length : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
        simp only [node, subdivision, Icc.coe_convexComb, Nat.cast_add, Nat.cast_one]
        field_simp
        ring)
      rw [h2, letterLoop_subdivision]
      rfl
    rw [h1, class_signedLoop, FreeGroup.mul_mk, List.take_succ_eq_append_getElem h,
      List.reverse_append]
    rfl

/-- **The class of the loop of a word** `x`. The product of two loops in the fundamental group is
the second loop followed by the first one, so that the letters appear in the reversed order. -/
theorem class_letterLoop (hx : 0 < x.length) :
    WedgeSum.circleFundamentalGroupMulEquiv S (FundamentalGroup.fromPath (.mk (letterLoop hx))) =
      FreeGroup.mk x.reverse := by
  have h := class_letterLoop_aux hx x.length le_rfl
  rw [List.take_length] at h
  rw [← h]
  have h0 : node x.length 0 hx.le = 0 := Subtype.ext (by simp [node])
  have h1 : node x.length x.length le_rfl = 1 := Subtype.ext (by
    have : (x.length : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    simp [node, this])
  refine congrArg (WedgeSum.circleFundamentalGroupMulEquiv S) (congrArg FundamentalGroup.fromPath
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun τ => ?_))))
  change letterLoop hx τ = letterLoop hx (Icc.convexComb _ _ τ)
  rw [h0, h1]
  congr 1
  exact Subtype.ext (by simp)

theorem homotopic_attachingLoop (hx : 0 < x.length) :
    (letterLoop hx).Homotopic (PresentationComplex.attachingLoop (FreeGroup.mk x.reverse)) := by
  have h := (class_letterLoop hx).trans
    (PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop (FreeGroup.mk x.reverse)).symm
  exact Path.Homotopic.Quotient.eq.1
    (congrArg FundamentalGroup.toPath ((WedgeSum.circleFundamentalGroupMulEquiv S).injective h))

/-- The fundamental group of a wedge of circles with a `2`-cell that is attached along a word. -/
theorem nonempty_letterComplex_mulEquiv (hx : 0 < x.length) :
    Nonempty (FundamentalGroup (LetterComplex hx) (TwoCellAttachment.incl _ (WedgeSum.base _)) ≃*
      PresentedGroup {FreeGroup.mk x}) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_twoCellAttachment (fun _ : Unit => letterLoop hx)
    (fun r : ({FreeGroup.mk x.reverse} : Set (FreeGroup S)) =>
      PresentationComplex.attachingLoop r.1)
    (fun _ => ((homotopic_attachingLoop hx).map _).trans
      (TwoCellAttachment.homotopic_map_incl (⟨_, rfl⟩ : ({_} : Set (FreeGroup S)))))
    (by
      rintro ⟨_, rfl⟩
      exact ((homotopic_attachingLoop hx).symm.map _).trans
        (TwoCellAttachment.homotopic_map_incl ()))
  obtain ⟨e'⟩ := nonempty_presentedGroup_mulEquiv (invertGenerators S)
    (.inr (invertGenerators_mk_reverse x))
  exact ⟨(e.trans (PresentationComplex.fundamentalGroupMulEquiv _)).trans e'⟩

end Class

/-! ### Polygons with one vertex -/

instance (u : List Letter) : PathConnectedSpace (WordSpace u) := by
  have : PathConnectedSpace Disk := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  refine Surjective.pathConnectedSpace (f := fun z : Disk =>
    (Quot.mk _ ⟨(), z⟩ : WordSpace u)) ?_ (continuous_quot_mk.comp continuous_sigmaMk)
  rintro ⟨⟨⟩, z⟩
  exact ⟨z, rfl⟩

section Polygon

variable {S : Type} {x : List (S × Bool)} {ν : S → ℕ} (hν : Injective ν)
  (hS : ∀ s, ∃ b, (s, b) ∈ x) (hx : 0 < x.length)
  (hc : ∀ k < x.length, corner (nameWord ν x) k = corner (nameWord ν x) 0)

include hν hS hx hc

/-- **The fundamental group of a polygon with one vertex** is the group with the letters as
generators and the word as the only relator. -/
theorem nonempty_fundamentalGroup_mulEquiv (p : WordSpace (nameWord ν x)) :
    Nonempty (FundamentalGroup (WordSpace (nameWord ν x)) p ≃*
      PresentedGroup {FreeGroup.mk x}) := by
  obtain ⟨e⟩ := nonempty_letterComplex_mulEquiv hx
  let h := wordSpaceHomeomorph hν hS hx hc
  have : PathConnectedSpace (LetterComplex hx) := h.surjective.pathConnectedSpace h.continuous
  exact ⟨(FundamentalGroup.homeomorphMulEquiv h p).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _).trans e)⟩

omit hν hS hc in
theorem finiteCWType_letterComplex_and_eulerChar [Finite S] :
    ∃ _ : FiniteCWType (LetterComplex hx), eulerChar (LetterComplex hx) = 2 - Nat.card S := by
  let _ := WedgeSum.circleCWComplex (S := S)
  let _ : Topology.CWComplex (univ : Set (LetterComplex hx)) :=
    TwoCellAttachment.cwComplex _ fun _ => WedgeSum.isEmpty_cell_circleCWComplex
  have h0 := Nat.card_congr (TwoCellAttachment.cwComplexCellEquiv (fun _ : Unit => letterLoop hx)
    (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) (m := 0) (by norm_num))
  have h1 := Nat.card_congr ((TwoCellAttachment.cwComplexCellEquiv
    (fun _ : Unit => letterLoop hx) (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) (m := 1)
      (by norm_num)).trans WedgeSum.circleCellOneEquiv)
  have h2 := Nat.card_congr (TwoCellAttachment.cwComplexCellTwoEquiv
    (fun _ : Unit => letterLoop hx) (fun _ => WedgeSum.isEmpty_cell_circleCWComplex))
  have h3 : ∀ n, 3 ≤ n → IsEmpty (RelCWComplex.cell (univ : Set (LetterComplex hx)) n) :=
    fun n hn =>
      have := WedgeSum.isEmpty_cell_circleCWComplex (S := S) (by omega : 2 ≤ n)
      (TwoCellAttachment.cwComplexCellEquiv _ _ (by omega)).isEmpty
  have : RelCWComplex.Finite (univ : Set (LetterComplex hx)) := {
    finite_cell := by
      rintro (_ | _ | _ | n)
      · exact .of_equiv _ (TwoCellAttachment.cwComplexCellEquiv (fun _ : Unit => letterLoop hx)
          (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) (m := 0) (by norm_num)).symm
      · exact .of_equiv _ ((TwoCellAttachment.cwComplexCellEquiv (fun _ : Unit => letterLoop hx)
          (fun _ => WedgeSum.isEmpty_cell_circleCWComplex) (m := 1) (by norm_num)).trans
            WedgeSum.circleCellOneEquiv).symm
      · exact .of_equiv _ (TwoCellAttachment.cwComplexCellTwoEquiv
          (fun _ : Unit => letterLoop hx) (fun _ => WedgeSum.isEmpty_cell_circleCWComplex)).symm
      · have := h3 (n + 3) (by omega)
        infer_instance
    eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨3, h3⟩ }
  have h4 : FiniteCWType (LetterComplex hx) := (Homeomorph.Set.univ _).symm.finiteCWType
  refine ⟨h4, ?_⟩
  rw [eulerChar_eq_cwEulerChar (C := (univ : Set (LetterComplex hx)))
    (Homeomorph.Set.univ _).symm.toHomotopyEquiv, cwEulerChar_eq_sum_range _ h3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2]
  simp
  ring

/-- The polygon with one vertex has the homotopy type of a finite CW complex. -/
theorem finiteCWType_nameWord [Finite S] : FiniteCWType (WordSpace (nameWord ν x)) := by
  have := (finiteCWType_letterComplex_and_eulerChar hx).1
  exact (wordSpaceHomeomorph hν hS hx hc).finiteCWType

/-- **The Euler characteristic of a polygon with one vertex** and `n` different letters is
`2 - n`. -/
theorem eulerChar_nameWord [Finite S] [FiniteCWType (WordSpace (nameWord ν x))] :
    eulerChar (WordSpace (nameWord ν x)) = 2 - Nat.card S := by
  obtain ⟨_, h⟩ := finiteCWType_letterComplex_and_eulerChar hx
  rw [← h]
  exact (wordSpaceHomeomorph hν hS hx hc).eulerChar_eq

end Polygon

end TopComb.TriangulatedSurfaces
