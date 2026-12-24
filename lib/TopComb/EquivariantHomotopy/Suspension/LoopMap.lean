module

public import TopComb.EquivariantHomotopy.Suspension.LoopRestriction
public import TopComb.EquivariantHomotopy.Suspension.SmashAdjunction
public import TopComb.EquivariantHomotopy.Suspension.DiskPair
public import TopComb.GCW.Whitehead

/-!
# Maps of loop spaces induced by highly connected maps

Let `f : B → B'` be a pointed `G`-map and let `(S, {s₀})` be a relative `H`-complex for a subgroup
`H` of `G`. If for each `n`-cell of type `J` the map `f^J : B^J → B'^J` has the disk lifting
property in dimension `n + q`, then the map `Map_*(S, B)^H → Map_*(S, B')^H` of spaces of pointed
`H`-maps has the disk lifting property in dimension `q` (`TopComb.hasDiskLifting_loopMap`). For
`S = S^V` this is the effect of `Ω^V` on the connectivity of equivariant maps; compare
T. tom Dieck, *Transformation Groups*, Section II.2, p. 107–110.
-/

@[expose] public section

noncomputable section

open Set Metric Topology unitInterval TauCeti

universe u v

namespace TopComb

/-! ### Homotopies which retrace themselves on the boundary -/

/-- Let `(P, B)` be a disk pair, let `F` be a homotopy from `f₀` to `f₁` and `E` a homotopy from
`f₁` to `f₂` which runs backwards along `F` on `B`. Then there is a homotopy from `f₀` to `f₂` which
is stationary on `B`. -/
theorem IsDiskPair.exists_homotopy_of_retracing {P : Type} [TopologicalSpace P] {B : Set P} {n : ℕ}
    (hP : IsDiskPair B n) {A : Type u} [TopologicalSpace A] (F E : C(I × P, A))
    (h1 : ∀ x, E (0, x) = F (1, x)) (hE : ∀ t, ∀ x ∈ B, E (t, x) = F (σ t, x)) :
    ∃ K : C(I × P, A), (∀ x, K (0, x) = F (0, x)) ∧ (∀ x, K (1, x) = E (1, x)) ∧
      ∀ t, ∀ x ∈ B, K (t, x) = F (0, x) := by
  let e : P ≃ₜ ULift.{u} P := Homeomorph.ulift.symm
  have hB : HasHomotopyExtensionProperty B :=
    hasHomotopyExtensionProperty_iff.2 fun f H hH ↦ hP.exists_homotopy_extension f H hH
  have hB' := hB.image_of_isClosed e hP.isClosed
  let F' : (⟨fun x ↦ F (0, x.down), by fun_prop⟩ : C(ULift.{u} P, A)).Homotopy
      ⟨fun x ↦ F (1, x.down), by fun_prop⟩ :=
    ⟨⟨fun p ↦ F (p.1, p.2.down), by fun_prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let E' : (⟨fun x ↦ F (1, x.down), by fun_prop⟩ : C(ULift.{u} P, A)).Homotopy
      ⟨fun x ↦ E (1, x.down), by fun_prop⟩ :=
    ⟨⟨fun p ↦ E (p.1, p.2.down), by fun_prop⟩, fun x ↦ h1 x.down, fun _ ↦ rfl⟩
  obtain ⟨K⟩ := hB'.homotopicRel_of_retracing F' E' (by
    rintro t _ ⟨x, hx, rfl⟩
    exact hE t x hx)
  exact ⟨⟨fun p ↦ K (p.1, ⟨p.2⟩), by fun_prop⟩, fun x ↦ K.apply_zero _, fun x ↦ K.apply_one _,
    fun t x hx ↦ K.eq_fst t ⟨x, hx, rfl⟩⟩

/-! ### Extension of maps on products of disks -/

section Extension

variable {G : Type v} [Group G] {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [MulAction G B] [MulAction G B'] [ContinuousConstSMul G B] [ContinuousConstSMul G B']

/-- The space of pairs of a map `S^{q-1} → B` and an extension `D^q → B'` of its composite with
`f`. -/
def ResPair (f : C(B, B')) (hfG : ∀ (g : G) y, f (g • y) = g • f y) (q : ℕ) :
    SubMulAction G (C(CubeDisk.boundary q, B) × C(CubeDisk q, B')) where
  carrier := {p | ∀ x : CubeDisk.boundary q, f (p.1 x) = p.2 x}
  smul_mem' g p hp x := (hfG g (p.1 x)).trans (congrArg (g • ·) (hp x))

/-- The map which sends `w : D^q → B` to its restriction to the boundary and to `f ∘ w`. -/
def toResPair (f : C(B, B')) (hfG : ∀ (g : G) y, f (g • y) = g • f y) (q : ℕ) :
    C(C(CubeDisk q, B), ResPair f hfG q) where
  toFun w := ⟨(w.comp (ContinuousMap.subtypeVal _), f.comp w), fun _ ↦ rfl⟩
  continuous_toFun := ((ContinuousMap.continuous_precomp _).prodMk
    (ContinuousMap.continuous_postcomp f)).subtype_mk _

theorem toResPair_smul (f : C(B, B')) (hfG : ∀ (g : G) y, f (g • y) = g • f y) (q : ℕ) (g : G)
    (w : C(CubeDisk q, B)) : toResPair f hfG q (g • w) = g • toResPair f hfG q w :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun x ↦ hfG g (w x)))

/-- If `f^K : B^K → B'^K` has the disk lifting property in dimension `n + q`, then the map
`TopComb.toResPair` has, on `K`-fixed points, the disk lifting property in dimension `n`. -/
theorem hasDiskLifting_toResPair (f : C(B, B')) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    {K : Subgroup G} {n q : ℕ} (hK : HasDiskLifting (fixedSetMap f hfG K) (n + q)) :
    HasDiskLifting (fixedRestrict (toResPair f hfG q) (toResPair_smul f hfG q) univ K) n := by
  classical
  have : CompactSpace (CubeDisk.boundary q) :=
    isCompact_iff_compactSpace.1 (CubeDisk.isClosed_boundary q).isCompact
  intro α β hαβ
  have hfixα : ∀ x y, (α x).1 y ∈ MulAction.fixedPoints K B := fun x y g ↦
    congrArg (fun w : C(CubeDisk q, B) ↦ w y) ((α x).2.2 g)
  have hfixβ₁ : ∀ x y, (β x).1.1.1 y ∈ MulAction.fixedPoints K B := fun x y g ↦
    congrArg (fun w : ResPair f hfG q ↦ w.1.1 y) ((β x).2 g)
  have hfixβ₂ : ∀ x y, (β x).1.1.2 y ∈ MulAction.fixedPoints K B' := fun x y g ↦
    congrArg (fun w : ResPair f hfG q ↦ w.1.2 y) ((β x).2 g)
  set D : Set (CubeDisk n × CubeDisk q) :=
    {w | w.1 ∈ CubeDisk.boundary n ∨ w.2 ∈ CubeDisk.boundary q}
  -- The map on the boundary of the product.
  let k : D → MulAction.fixedPoints K B := fun w ↦
    if hw : w.1.1 ∈ CubeDisk.boundary n then ⟨(α ⟨w.1.1, hw⟩).1 w.1.2, hfixα _ _⟩
    else ⟨(β w.1.1).1.1.1 ⟨w.1.2, w.2.resolve_left hw⟩, hfixβ₁ _ _⟩
  have hk1 : ∀ w (hw : w.1.1 ∈ CubeDisk.boundary n), (k w : B) = (α ⟨w.1.1, hw⟩).1 w.1.2 :=
    fun w hw ↦ by simp only [k, dite_eq_left hw]
  have hk2 : ∀ w (hw : w.1.2 ∈ CubeDisk.boundary q),
      (k w : B) = (β w.1.1).1.1.1 ⟨w.1.2, hw⟩ := fun w hw ↦ by
    by_cases h1 : w.1.1 ∈ CubeDisk.boundary n
    · rw [hk1 w h1]
      exact (congrArg (fun p : MulAction.fixedPoints K (ResPair f hfG q) ↦
        p.1.1.1 ⟨w.1.2, hw⟩) (hαβ ⟨w.1.1, h1⟩)).symm
    · simp only [k, dite_eq_right h1]
  have hk : Continuous k := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    have hc1 : IsClosed {w : D | w.1.1 ∈ CubeDisk.boundary n} :=
      (CubeDisk.isClosed_boundary n).preimage (continuous_fst.comp continuous_subtype_val)
    have hc2 : IsClosed {w : D | w.1.2 ∈ CubeDisk.boundary q} :=
      (CubeDisk.isClosed_boundary q).preimage (continuous_snd.comp continuous_subtype_val)
    have hcov : (univ : Set D) = {w : D | w.1.1 ∈ CubeDisk.boundary n} ∪
        {w : D | w.1.2 ∈ CubeDisk.boundary q} := (eq_univ_of_forall fun w ↦ w.2).symm
    rw [← continuousOn_univ, hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hc1 hc2
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun w : {w : D | w.1.1 ∈ CubeDisk.boundary n} ↦
          (α ⟨w.1.1.1, w.2⟩).1 := by fun_prop
      exact (h1.eval (by fun_prop : Continuous fun w : {w : D |
        w.1.1 ∈ CubeDisk.boundary n} ↦ w.1.1.2)).congr fun w ↦ (hk1 w.1 w.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun w : {w : D | w.1.2 ∈ CubeDisk.boundary q} ↦
          (β w.1.1.1).1.1.1 := by fun_prop
      let c : {w : D | w.1.2 ∈ CubeDisk.boundary q} → CubeDisk.boundary q :=
        fun w ↦ ⟨w.1.1.2, w.2⟩
      have h2 : Continuous c := by fun_prop
      exact (h1.eval h2).congr fun w ↦ (hk2 w.1 w.2).symm
  have hβ₂ : Continuous fun w : CubeDisk n × CubeDisk q ↦ (β w.1).1.1.2 w.2 := by
    have h1 : Continuous fun w : CubeDisk n × CubeDisk q ↦ (β w.1).1.1.2 := by fun_prop
    exact h1.eval continuous_snd
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hK.exists_lift_pair
    ((IsDiskPair.cubeDisk n).prod (IsDiskPair.cubeDisk q)) ⟨k, hk⟩
    ⟨fun w ↦ ⟨(β w.1).1.1.2 w.2, hfixβ₂ _ _⟩, hβ₂.subtype_mk _⟩ (by
      rintro ⟨⟨x, y⟩, hxy⟩
      refine Subtype.ext ?_
      change (β x).1.1.2 y = f (k ⟨(x, y), hxy⟩)
      rcases hxy with hx | hy
      · rw [hk1 _ hx]
        exact congrArg (fun p : MulAction.fixedPoints K (ResPair f hfG q) ↦ p.1.1.2 y)
          (hαβ ⟨x, hx⟩)
      · rw [hk2 _ hy]
        exact ((β x).1.2 ⟨y, hy⟩).symm)
  let A : C(CubeDisk n, C(CubeDisk q, B)) := ((ContinuousMap.subtypeVal _).comp a').curry
  have hA : ∀ x, A x ∈ (univ ∩ MulAction.fixedPoints K C(CubeDisk q, B) : Set _) := fun x ↦
    ⟨mem_univ _, fun g ↦ ContinuousMap.ext fun y ↦ (a' (x, y)).2 g⟩
  have hres : ∀ x (y : CubeDisk.boundary q), (β x).1.1.1 y = A x y := fun x y ↦
    (hk2 ⟨(x, y), .inr y.2⟩ y.2).symm.trans (congrArg Subtype.val (ha' ⟨(x, y), .inr y.2⟩)).symm
  let L' : C(I × CubeDisk n, C(CubeDisk q, B')) :=
    ((ContinuousMap.subtypeVal _).comp
      (L.comp ⟨fun p : (I × CubeDisk n) × CubeDisk q ↦ (p.1.1, (p.1.2, p.2)), by fun_prop⟩)).curry
  have hL'2 : ∀ t x (y : CubeDisk.boundary q), L' (t, x) y = (β x).1.1.2 y := fun t x y ↦
    congrArg Subtype.val (hLs t ⟨(x, y), .inr y.2⟩)
  let M : I × CubeDisk n → MulAction.fixedPoints K (ResPair f hfG q) := fun p ↦
    ⟨⟨((β p.2).1.1.1, L' p), fun y ↦ ((β p.2).1.2 y).trans (hL'2 p.1 p.2 y).symm⟩, fun g ↦
      Subtype.ext (Prod.ext (by
        have h := congrArg (fun w : ResPair f hfG q ↦ w.1.1) ((β p.2).2 g)
        exact h) (ContinuousMap.ext fun y ↦ (L (p.1, (p.2, y))).2 g))⟩
  have hM : Continuous M := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ L'.continuous) _) _
    fun_prop
  refine ⟨⟨fun x ↦ ⟨A x, hA x⟩, by fun_prop⟩, fun x ↦ ?_, ⟨M, hM⟩, fun x ↦ ?_, fun x ↦ ?_,
    fun t x ↦ ?_⟩
  · refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    exact (congrArg Subtype.val (ha' ⟨(x, y), .inl x.2⟩)).trans (hk1 ⟨(x, y), .inl x.2⟩ x.2)
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun y ↦ ?_)))
    exact congrArg Subtype.val (hL0 (x, y))
  · refine Subtype.ext (Subtype.ext (Prod.ext (ContinuousMap.ext fun y ↦ hres x y)
      (ContinuousMap.ext fun y ↦ ?_)))
    exact congrArg Subtype.val (hL1 (x, y))
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun y ↦ ?_)))
    exact congrArg Subtype.val (hLs t ⟨(x, y), .inl x.2⟩)

end Extension

/-! ### The map of loop spaces -/

section LoopMap

variable {G : Type v} [Group G] {S : Type u} [TopologicalSpace S] [MulAction G S]
  [ContinuousConstSMul G S] {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [MulAction G B] [MulAction G B'] [ContinuousConstSMul G B] [ContinuousConstSMul G B']
  {s₀ : S} {b₀ : B} {b₀' : B'} (hs₀ : ∀ g : G, g • s₀ = s₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
  (hb₀' : ∀ g : G, g • b₀' = b₀')

/-- The map `Ω^S f : Ω^S B → Ω^S B'`, `w ↦ f ∘ w`, of a pointed `G`-map `f : B → B'`. -/
def loopMap (f : PointedEquivariantMap G B B' b₀ b₀') :
    PointedEquivariantMap G (PointedMaps hs₀ hb₀) (PointedMaps hs₀ hb₀') PointedMaps.const
      PointedMaps.const :=
  ⟨{  toFun := fun w ↦ PointedMaps.ofMap (f.1.toContinuousMap.comp w.1)
        ((congrArg f.1 w.apply_base).trans f.2)
      continuous_toFun := Continuous.subtype_mk
        ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val) _
      map_smul' := fun g _ ↦ PointedMaps.ext fun _ ↦ f.1.map_smul g _ },
    PointedMaps.ext fun _ ↦ f.2⟩

@[simp]
theorem loopMap_apply (f : PointedEquivariantMap G B B' b₀ b₀') (w : PointedMaps hs₀ hb₀) (s : S) :
    (loopMap hs₀ hb₀ hb₀' f).1 w s = f.1 (w s) := rfl

/-- **Connectivity of maps of loop spaces.** Let `H` be a subgroup of `G`, let `S` be a compact
Hausdorff space with a relative `H`-complex structure on `(S, {s₀})`, and let `f : B → B'` be a
pointed `G`-map. If for each `n`-cell of type `J` the map `f^J` has the disk lifting property in
dimension `n + q`, then `(Ω^S f)^H` has the disk lifting property in dimension `q`. -/
theorem hasDiskLifting_loopMap [CompactSpace S] [T2Space S] [TopologicalSpace G]
    [ContinuousSMul G S] [ContinuousSMul G B] [ContinuousSMul G B']
    (H : Subgroup G) (f : PointedEquivariantMap G B B' b₀ b₀') {q : ℕ}
    (K : RelGCWComplex H (univ : Set S) {s₀})
    (hK : ∀ n (j : K.cell n), HasDiskLifting (fixedSetMap f.1.toContinuousMap
      (fun (h : H) y ↦ f.1.map_smul (h : G) y) (K.isotropy n j)) (n + q)) :
    HasDiskLifting (fixedSetMap (loopMap hs₀ hb₀ hb₀' f).1.toContinuousMap
      (loopMap hs₀ hb₀ hb₀' f).1.map_smul H) q := by
  have : CompactSpace (CubeDisk.boundary q) :=
    isCompact_iff_compactSpace.1 (CubeDisk.isClosed_boundary q).isCompact
  intro α β hαβ
  let fc : C(B, B') := f.1.toContinuousMap
  let fH : ∀ (h : H) y, fc (h • y) = h • fc y := fun h y ↦ f.1.map_smul (h : G) y
  have hαβ' : ∀ (x : CubeDisk.boundary q) s, fc ((α x).1 s) = (β x).1 s := fun x s ↦
    (congrArg (fun w : MulAction.fixedPoints H (PointedMaps hs₀ hb₀') ↦ w.1 s) (hαβ x)).symm
  have hαH : ∀ x (g : H) s, (α x).1 (g • s) = g • (α x).1 s := fun x g s ↦
    PointedMaps.mem_fixedPoints_iff.1 (α x).2 g g.2 s
  have hβH : ∀ x (g : H) s, (β x).1 (g • s) = g • (β x).1 s := fun x g s ↦
    PointedMaps.mem_fixedPoints_iff.1 (β x).2 g g.2 s
  -- The data on the relative complex.
  let h : I × S → ResPair fc fH q := fun p ↦
    ⟨(⟨fun x ↦ (α x).1 p.2, PointedMaps.continuous_apply
        (continuous_subtype_val.comp α.continuous) continuous_const⟩,
      ⟨fun x ↦ (β x).1 p.2, PointedMaps.continuous_apply
        (continuous_subtype_val.comp β.continuous) continuous_const⟩), fun x ↦ hαβ' x p.2⟩
  have hh : Continuous h := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact PointedMaps.continuous_apply (T := (I × S) × CubeDisk.boundary q)
        (continuous_subtype_val.comp (α.continuous.comp continuous_snd))
        (continuous_snd.comp continuous_fst)
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact PointedMaps.continuous_apply (T := (I × S) × CubeDisk q)
        (continuous_subtype_val.comp (β.continuous.comp continuous_snd))
        (continuous_snd.comp continuous_fst)
  obtain ⟨F, L, hF, hFG, hFh, hL, hLG, hLκ, -, hFL⟩ := K.exists_extend_lift (toResPair fc fH q)
    (toResPair_smul fc fH q) (S := fun _ ↦ univ) monotone_const (fun _ _ _ _ ↦ mem_univ _)
    (fun n j ↦ hasDiskLifting_toResPair fc fH (hK n j)) h hh.continuousOn
    (fun g t s _ ↦ Subtype.ext (Prod.ext (ContinuousMap.ext fun x ↦ hαH x g s)
      (ContinuousMap.ext fun x ↦ hβH x g s)))
    (fun _ ↦ ContinuousMap.const _ b₀) continuousOn_const
    (fun g _ _ ↦ ContinuousMap.ext fun _ ↦ (hb₀ g).symm) (fun _ _ ↦ mem_univ _) (by
      rintro _ rfl
      exact Subtype.ext (Prod.ext (ContinuousMap.ext fun x ↦ (α x).1.apply_base.symm)
        (ContinuousMap.ext fun x ↦ f.2.trans (β x).1.apply_base.symm)))
  have hF' : Continuous F := by
    rwa [univ_prod_univ, continuousOn_univ] at hF
  have hL' : Continuous L := continuousOn_univ.1 hL
  have hF1 : Continuous fun p ↦ (F p).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hF')
  have hF2 : Continuous fun p ↦ (F p).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp hF')
  have hFs : ∀ t, F (t, s₀) = h (t, s₀) := fun t ↦ hFh (t, s₀) (.inr ⟨mem_univ _, rfl⟩)
  have hF0 : ∀ s, F (0, s) = h (0, s) := fun s ↦ hFh (0, s) (.inl ⟨rfl, mem_univ s⟩)
  -- The extension over the disk, with boundary values homotopic to the given ones.
  let Φ : C(CubeDisk q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun x ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ L s x, (by fun_prop)⟩
        (congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLκ s₀ rfl)),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLG ⟨g, hg⟩ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : CubeDisk q × S ↦ L p.2 p.1
      fun_prop)) _⟩
  let Ψ : C(I × CubeDisk.boundary q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun p ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ (F (σ p.1, s)).1.1 p.2, (by fun_prop)⟩ (by
        change (F (σ p.1, s₀)).1.1 p.2 = b₀
        rw [hFs]
        exact (α p.2).1.apply_base),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : ResPair fc fH q ↦ w.1.1 p.2) (hFG ⟨g, hg⟩ _ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : (I × CubeDisk.boundary q) × S ↦ (F (σ p.1.1, p.2)).1.1 p.1.2
      fun_prop)) _⟩
  obtain ⟨Γ, hΓ0, hΓ⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_extension Φ Ψ fun x ↦ by
    refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
    change (F (σ 0, s)).1.1 x = L s x
    rw [symm_zero, ← hFL s (mem_univ s)]
    rfl
  let E₁ : C(I × CubeDisk q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀')) :=
    ⟨fun p ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ (F (p.1, s)).1.2 p.2, (by fun_prop)⟩ (by
        change (F (p.1, s₀)).1.2 p.2 = b₀'
        rw [hFs]
        exact (β p.2).1.apply_base),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : ResPair fc fH q ↦ w.1.2 p.2) (hFG ⟨g, hg⟩ _ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : (I × CubeDisk q) × S ↦ (F (p.1.1, p.2)).1.2 p.1.2
      fun_prop)) _⟩
  let Λ := fixedSetMap (loopMap hs₀ hb₀ hb₀' f).1.toContinuousMap
      (loopMap hs₀ hb₀ hb₀' f).1.map_smul H
  obtain ⟨M, hM0, hM1, hMB⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_of_retracing E₁ (Λ.comp Γ)
    (fun x ↦ by
      refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
      change fc ((Γ (0, x)).1 s) = (F (1, s)).1.2 x
      rw [hΓ0, ← hFL s (mem_univ s)]
      rfl)
    (fun t x hx ↦ by
      refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
      change fc ((Γ (t, x)).1 s) = (F (σ t, s)).1.2 x
      rw [hΓ t ⟨x, hx⟩]
      exact (F (σ t, s)).2 ⟨x, hx⟩)
  have hE₁ : ∀ x, E₁ (0, x) = β x := fun x ↦ Subtype.ext (PointedMaps.ext fun s ↦
    congrArg (fun w : ResPair fc fH q ↦ w.1.2 x) (hF0 s))
  refine ⟨Γ.comp ⟨fun x ↦ (1, x), by fun_prop⟩, fun x ↦ ?_, M, fun x ↦ (hM0 x).trans (hE₁ x),
    hM1, fun t x ↦ (hMB t x x.2).trans (hE₁ x)⟩
  refine (hΓ 1 x).trans (Subtype.ext (PointedMaps.ext fun s ↦ ?_))
  change (F (σ 1, s)).1.1 x = (α x).1 s
  rw [symm_one, hF0]
  rfl

end LoopMap

end TopComb
