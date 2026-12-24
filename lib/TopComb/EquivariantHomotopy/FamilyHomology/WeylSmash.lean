module

public import TopComb.EquivariantHomotopy.FamilyHomology.SmashFixedPoints
public import TopComb.EquivariantHomotopy.FamilyHomology.WeylModels

/-!
# The fixed points of `E𝔉₁/E𝔉₂ ∧ Y` in terms of `EW`

Let `(E₁, E₂)` be a pair of `G`-spaces with `E₂` closed and `E₂^H = ∅`, let `W = NH/H`, and let `Y`
be a pointed `G`-space. A `W`-map `c : E₁^H → EW` to Milnor's space `EW = W * W * ⋯` gives, together
with the restriction to the `H`-fixed points, a map
`weylSmashClass c : [X, E₁/E₂ ∧ Y]^0_G → [X^H, EW₊ ∧ Y^H]^0_W`. It does not depend on `c`
(`weylSmashClass_eq`). If `E₁^H` is `W`-homotopy equivalent to `EW`, it is bijective if and only if
the restriction `[X, E₁/E₂ ∧ Y]^0_G → [X^H, (E₁^H)₊ ∧ Y^H]^0_W` is (`bijective_weylSmashClass_iff`).
Compare T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (II.7.3) and (II.7.4).
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u

section Classes

variable {K X Q Q' Q'' : Type*} [Group K] [TopologicalSpace X] [TopologicalSpace Q]
  [TopologicalSpace Q'] [TopologicalSpace Q''] [MulAction K X] [MulAction K Q] [MulAction K Q']
  [MulAction K Q''] {x₀ : X} {q₀ : Q} {q₀' : Q'} {q₀'' : Q''}

/-- The map `[X, Q]^0_K → [X, Q']^0_K` given by composition with a pointed `K`-map `f : Q → Q'`. -/
def pointedClassesMap (f : PointedEquivariantMap K Q Q' q₀ q₀') :
    PointedEquivariantHomotopyClasses K X Q x₀ q₀ →
      PointedEquivariantHomotopyClasses K X Q' x₀ q₀' :=
  Quotient.lift (fun g => .mk ⟨f.1.comp g.1, (congrArg f.1 g.2).trans f.2⟩) fun _ _ ⟨L, hL⟩ =>
    PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 ⟨⟨⟨⟨fun p => f.1 (L p),
      f.1.continuous.comp L.continuous⟩, fun x => congrArg f.1 (L.apply_zero x),
        fun x => congrArg f.1 (L.apply_one x)⟩, fun t a x =>
          (congrArg f.1 (L.map_smul t a x)).trans (f.1.map_smul a _)⟩,
            fun t => (congrArg f.1 (hL t)).trans f.2⟩

theorem pointedClassesMap_mk (f : PointedEquivariantMap K Q Q' q₀ q₀')
    (g : PointedEquivariantMap K X Q x₀ q₀) :
    pointedClassesMap f (.mk g) = .mk ⟨f.1.comp g.1, (congrArg f.1 g.2).trans f.2⟩ :=
  rfl

/-- Pointed `K`-maps which are homotopic through pointed `K`-maps induce the same map on homotopy
classes. -/
theorem pointedClassesMap_eq (f f' : PointedEquivariantMap K Q Q' q₀ q₀') (F : C(I × Q, Q'))
    (hF : ∀ t (a : K) x, F (t, a • x) = a • F (t, x)) (h0 : ∀ x, F (0, x) = f.1 x)
    (h1 : ∀ x, F (1, x) = f'.1 x) (hb : ∀ t, F (t, q₀) = q₀') :
    (pointedClassesMap f : PointedEquivariantHomotopyClasses K X Q x₀ q₀ → _) =
      pointedClassesMap f' := by
  funext z
  induction z using Quotient.inductionOn with
  | h g =>
    exact PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 ⟨⟨⟨⟨fun p => F (p.1, g.1 p.2),
      by fun_prop⟩, fun x => h0 _, fun x => h1 _⟩, fun t a x =>
        (congrArg (fun y => F (t, y)) (g.1.map_smul a x)).trans (hF t a _)⟩,
          fun t => (congrArg (fun y => F (t, y)) g.2).trans (hb t)⟩

end Classes

section PlusSmash

variable {K : Type*} [Group K] {A A' A'' Y : Type*} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace A''] [TopologicalSpace Y] [MulAction K A] [MulAction K A'] [MulAction K A'']
  [MulAction K Y] {y₀ : Y} (hy₀ : ∀ a : K, a • y₀ = y₀)

/-- The smash product `A₊ ∧ Y` of a `K`-space `A` with added base point and a pointed `K`-space
`Y`. -/
abbrev PlusSmash (A : Type*) [MulAction K A] : Type _ :=
  Smash (G := K) (X := AddBasepoint A) (Y := Y) (x₀ := Sum.inr ()) AddBasepoint.smul_base hy₀

/-- A `K`-homotopy `I × A → A'` induces a pointed `K`-homotopy `I × (A₊ ∧ Y) → A'₊ ∧ Y`. -/
theorem exists_plusSmash_homotopy (F : C(I × A, A'))
    (hF : ∀ t (a : K) x, F (t, a • x) = a • F (t, x)) :
    ∃ L : C(I × PlusSmash hy₀ A, PlusSmash hy₀ A'),
      (∀ t (a : K) z, L (t, a • z) = a • L (t, z)) ∧ (∀ t, L (t, Smash.base) = Smash.base) ∧
        ∀ t x y, L (t, Smash.mk (.inl x) y) = Smash.mk (.inl (F (t, x))) y := by
  let k : I × AddBasepoint A × Y → PlusSmash hy₀ A' := fun p =>
    Smash.mk (Sum.map (fun x => F (p.1, x)) id p.2.1) p.2.2
  have hs : Continuous fun p : I × (A ⊕ Unit) => (Sum.map (fun x => F (p.1, x)) id p.2 :
      A' ⊕ Unit) := by
    refine (Homeomorph.prodSumDistrib (X := I) (Y := A)
      (Z := Unit)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · exact continuous_inl.comp F.continuous
    · exact continuous_inr.comp continuous_snd
  have hk : Continuous k := Collapse.continuous_mk.comp
    ((hs.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  have hkw (t : I) (p : AddBasepoint A × Y) (hp : p ∈ wedgeSubMulAction (G := K)
      (x₀ := (Sum.inr () : AddBasepoint A)) AddBasepoint.smul_base hy₀) :
      k (t, p) = Smash.base := by
    refine Collapse.mk_of_mem ?_
    rcases hp with hp | hp
    · exact .inl (congrArg (Sum.map (fun x => F (t, x)) id) hp)
    · exact .inr hp
  let kt (t : I) : C(AddBasepoint A × Y, PlusSmash hy₀ A') := ⟨fun p => k (t, p), by fun_prop⟩
  let L : I × PlusSmash hy₀ A → PlusSmash hy₀ A' := fun p =>
    AdjunctionSpace.desc (kt p.1) (ContinuousMap.const _ Smash.base) (fun a => hkw p.1 a a.2) p.2
  have hL (t : I) (p : AddBasepoint A × Y) : L (t, Collapse.mk _ p) = k (t, p) := rfl
  refine ⟨⟨L, AdjunctionSpace.continuous_prod_iff.2 ⟨hk, continuous_const⟩⟩, fun t a z => ?_,
    fun _ => rfl, fun _ _ _ => rfl⟩
  induction z using Collapse.induction with
  | hmk p =>
    obtain ⟨x | _, y⟩ := p
    · exact congrArg (fun z => (Smash.mk (.inl z) (a • y) : PlusSmash hy₀ A')) (hF t a x)
    · rfl
  | hpt => exact (Smash.smul_base a).symm

/-- The pointed `K`-map `A₊ ∧ Y → A'₊ ∧ Y` induced by a `K`-map `A → A'`. -/
def plusSmashMap (c : EquivariantMap K A A') :
    PointedEquivariantMap K (PlusSmash hy₀ A) (PlusSmash hy₀ A') Smash.base Smash.base :=
  ⟨Collapse.descendEquivariant (y₀ := Smash.base)
    ⟨⟨fun p : AddBasepoint A × Y => (Smash.mk (Sum.map c id p.1) p.2 : PlusSmash hy₀ A'),
      Collapse.continuous_mk.comp (((c.continuous.sumMap continuous_id).comp
        continuous_fst).prodMk continuous_snd)⟩, fun a p => by
          obtain ⟨x | _, y⟩ := p
          · exact congrArg (fun z => (Smash.mk (.inl z) (a • y) : PlusSmash hy₀ A'))
              (c.map_smul a x)
          · rfl⟩
    Smash.smul_base (by
      rintro ⟨x, y⟩ hp
      refine Collapse.mk_of_mem (hp.imp (fun h => ?_) id)
      exact congrArg (Sum.map c id) h), rfl⟩

theorem plusSmashMap_mk (c : EquivariantMap K A A') (x : A) (y : Y) :
    (plusSmashMap hy₀ c).1 (Smash.mk (.inl x) y) = Smash.mk (.inl (c x)) y :=
  rfl

omit [TopologicalSpace A] [TopologicalSpace Y] in
/-- Two maps from `A₊ ∧ Y` which agree on the points `(x, y)`, `x ∈ A`, and on the base point are
equal. -/
theorem plusSmash_ext {Z : Type*} {f g : PlusSmash hy₀ A → Z} (hb : f Smash.base = g Smash.base)
    (h : ∀ x y, f (Smash.mk (.inl x) y) = g (Smash.mk (.inl x) y)) (z) : f z = g z := by
  induction z using Collapse.induction with
  | hmk p =>
    obtain ⟨x | _, y⟩ := p
    · exact h x y
    · have h1 : (Smash.mk (Sum.inr ()) y : PlusSmash hy₀ A) = Smash.base := Smash.mk_left y
      exact (congrArg f h1).trans (hb.trans (congrArg g h1).symm)
  | hpt => exact hb

variable {X : Type*} [TopologicalSpace X] [MulAction K X] {x₀ : X}

/-- Homotopic `K`-maps `A → A'` induce the same map `[X, A₊ ∧ Y]^0_K → [X, A'₊ ∧ Y]^0_K`. -/
theorem pointedClassesMap_plusSmashMap_eq {c c' : EquivariantMap K A A'}
    (h : EquivariantHomotopic c c') :
    (pointedClassesMap (plusSmashMap hy₀ c) :
      PointedEquivariantHomotopyClasses K X _ x₀ Smash.base → _) =
        pointedClassesMap (plusSmashMap hy₀ c') := by
  obtain ⟨F⟩ := h
  obtain ⟨L, hL, hLb, hLm⟩ := exists_plusSmash_homotopy hy₀ F.toContinuousMap F.map_smul
  refine pointedClassesMap_eq _ _ L hL ?_ ?_ hLb
  · refine plusSmash_ext hy₀ (hLb 0) fun x y => (hLm 0 x y).trans ?_
    exact congrArg (fun z => (Smash.mk (.inl z) y : PlusSmash hy₀ A')) (F.apply_zero x)
  · refine plusSmash_ext hy₀ (hLb 1) fun x y => (hLm 1 x y).trans ?_
    exact congrArg (fun z => (Smash.mk (.inl z) y : PlusSmash hy₀ A')) (F.apply_one x)

theorem pointedClassesMap_plusSmashMap_comp (c : EquivariantMap K A A')
    (c' : EquivariantMap K A' A'') (z : PointedEquivariantHomotopyClasses K X _ x₀ Smash.base) :
    pointedClassesMap (plusSmashMap hy₀ c') (pointedClassesMap (plusSmashMap hy₀ c) z) =
      pointedClassesMap (plusSmashMap hy₀ (c'.comp c)) z := by
  induction z using Quotient.inductionOn with
  | h g =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext fun x =>
      plusSmash_ext hy₀ (f := fun z => (plusSmashMap hy₀ c').1 ((plusSmashMap hy₀ c).1 z))
        (g := (plusSmashMap hy₀ (c'.comp c)).1) rfl (fun _ _ => rfl) (g.1 x)))

theorem pointedClassesMap_plusSmashMap_id
    (z : PointedEquivariantHomotopyClasses K X (PlusSmash hy₀ A) x₀ Smash.base) :
    pointedClassesMap (plusSmashMap hy₀ (EquivariantMap.id K A)) z = z := by
  induction z using Quotient.inductionOn with
  | h g =>
    exact congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext fun x =>
      plusSmash_ext hy₀ (f := (plusSmashMap hy₀ (EquivariantMap.id K A)).1) (g := id) rfl
        (fun _ _ => rfl) (g.1 x)))

/-- A `K`-homotopy equivalence `A → A'` induces a bijection
`[X, A₊ ∧ Y]^0_K → [X, A'₊ ∧ Y]^0_K`. -/
theorem bijective_pointedClassesMap_plusSmashMap (e : EquivariantHomotopyEquiv K A A') :
    Bijective (pointedClassesMap (plusSmashMap hy₀ e.toFun) :
      PointedEquivariantHomotopyClasses K X _ x₀ Smash.base → _) := by
  refine bijective_iff_has_inverse.2 ⟨pointedClassesMap (plusSmashMap hy₀ e.invFun),
    fun z => ?_, fun z => ?_⟩
  · rw [pointedClassesMap_plusSmashMap_comp, pointedClassesMap_plusSmashMap_eq hy₀ e.left_inv,
      pointedClassesMap_plusSmashMap_id]
  · rw [pointedClassesMap_plusSmashMap_comp, pointedClassesMap_plusSmashMap_eq hy₀ e.right_inv,
      pointedClassesMap_plusSmashMap_id]

end PlusSmash

section Weyl

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G} {E : GTopPair G} {Y : Type u}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [ContinuousSMul G E.carrier] [ContinuousSMul G Y] [T2Space E.carrier] [T2Space Y]
  {X : Type u} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (hE : IsClosed (E.sub : Set E.carrier))
  (hsub : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier)

local notation "EW" => MilnorJoin (NormalizerQuotient H)

/-- The map `[X, E₁/E₂ ∧ Y]^0_G → [X^H, EW₊ ∧ Y^H]^0_W`, `W = NH/H`: the restriction to the
`H`-fixed points, the identification `(E₁/E₂ ∧ Y)^H ≅ (E₁^H)₊ ∧ Y^H`, and the map induced by a
`W`-map `c : E₁^H → EW`. -/
def weylSmashClass (c : EquivariantMap (NormalizerQuotient H) (MulAction.fixedPoints H E.carrier)
    EW) : PointedEquivariantHomotopyClasses G X (PairSmash E hy₀) x₀ Smash.base →
      PointedEquivariantHomotopyClasses (NormalizerQuotient H) (MulAction.fixedPoints H X)
        (PlusSmash (smul_fixedBasepoint H hy₀) EW) ⟨x₀, fun h => hx₀ h⟩ Smash.base :=
  pointedClassesMap (plusSmashMap (smul_fixedBasepoint H hy₀) c) ∘
    smashFixedPointsClass hy₀ hx₀ hE hsub

/-- The map `weylSmashClass c` does not depend on the `W`-map `c : E₁^H → EW`. -/
theorem weylSmashClass_eq (c c' : EquivariantMap (NormalizerQuotient H)
    (MulAction.fixedPoints H E.carrier) EW) :
    weylSmashClass hy₀ hx₀ hE hsub c = weylSmashClass hy₀ hx₀ hE hsub c' :=
  congrArg (· ∘ smashFixedPointsClass hy₀ hx₀ hE hsub)
    (pointedClassesMap_plusSmashMap_eq _ (equivariantHomotopic_of_milnorJoin c c'))

/-- If `E₁^H` is `W`-homotopy equivalent to `EW`, then `weylSmashClass c` is bijective if and only
if the restriction to the `H`-fixed points is. -/
theorem bijective_weylSmashClass_iff (e : EquivariantHomotopyEquiv (NormalizerQuotient H)
    (MulAction.fixedPoints H E.carrier) EW) (c : EquivariantMap (NormalizerQuotient H)
      (MulAction.fixedPoints H E.carrier) EW) :
    Bijective (weylSmashClass hy₀ hx₀ hE hsub c) ↔
      Bijective (smashFixedPointsClass hy₀ hx₀ hE hsub) := by
  rw [weylSmashClass_eq hy₀ hx₀ hE hsub c e.toFun]
  exact Bijective.of_comp_iff' (bijective_pointedClassesMap_plusSmashMap _ e) _

end Weyl

end TopComb
