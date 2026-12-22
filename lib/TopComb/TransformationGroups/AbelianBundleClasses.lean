module

public import TopComb.TransformationGroups.PrincipalBundleMaps
public import TopComb.TransformationGroups.TwistedBundles

/-!
# Equivariant bundles with abelian structure group

T. tom Dieck, *Transformation Groups*, I (8.20), p. 65.

Choose a point in each fibre, with no continuity requirement. This identifies the underlying
set with `X × A`. The action is recorded by a cocycle `r(g,x)`, and a local chart about `x`
sends the chosen point over `y` to `t(x,y)`. The atlas and action axioms below say that changes
of charts and the action are continuous in these coordinates. Keeping a chart at each point
lets us multiply transition functions directly. Changing the chosen points multiplies the
data by an element of the gauge subgroup.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb.AbelianBundle

variable (G X A : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The two functions recording the action and chart coordinates. -/
abbrev Raw := (G × X → A) × (X → X → A)

variable {G X A}

/-- The algebraic action law and its topological compatibility with the local charts. -/
structure Compatible (d : Raw G X A) : Prop where
  cocycle : ∀ (g h : G) x, d.1 (g * h, x) = d.1 (g, h • x) * d.1 (h, x)
  overlap : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => d.2 x z / d.2 y z) y
  action : ∀ p : G × X, ContinuousAt (fun q : G × X =>
    d.2 (p.1 • p.2) (q.1 • q.2) * d.1 q / d.2 p.2 q.2) p

variable (G X A)

/-- Coordinate descriptions form an abelian group under pointwise multiplication. -/
def descriptions : Subgroup (Raw G X A) where
  carrier := {d | Compatible d}
  one_mem' := by
    refine ⟨fun _ _ _ => by simp, fun _ => Eventually.of_forall fun _ => ?_, fun _ => ?_⟩ <;>
      exact continuousAt_const
  mul_mem' := by
    intro d e hd he
    refine ⟨fun g h x => ?_, fun x => ?_, fun p => ?_⟩
    · simp only [Prod.fst_mul, Pi.mul_apply, hd.cocycle, he.cocycle]
      ac_rfl
    · filter_upwards [hd.overlap x, he.overlap x] with y hy hz
      refine (hy.mul hz).congr (Eventually.of_forall fun z => ?_)
      simp only [Prod.snd_mul, Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    · refine ((hd.action p).mul (he.action p)).congr (Eventually.of_forall fun q => ?_)
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
      ac_rfl
  inv_mem' := by
    intro d hd
    refine ⟨fun g h x => ?_, fun x => ?_, fun p => ?_⟩
    · simp [hd.cocycle, mul_comm]
    · filter_upwards [hd.overlap x] with y hy
      refine hy.inv.congr (Eventually.of_forall fun z => ?_)
      simp [div_eq_mul_inv, mul_comm]
    · refine (hd.action p).inv.congr (Eventually.of_forall fun z => ?_)
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- A representative in coordinates. -/
abbrev Data := ↥(descriptions G X A)

variable {G X A}

namespace Data

/-- Action on the chosen points. -/
abbrev act (d : Data G X A) := d.val.1

/-- Coordinate of the chosen point in a local chart. -/
abbrev frame (d : Data G X A) := d.val.2

theorem law (d : Data G X A) (g h : G) (x : X) :
    d.act (g * h, x) = d.act (g, h • x) * d.act (h, x) :=
  d.property.cocycle g h x

@[simp]
theorem act_one (d : Data G X A) (x : X) : d.act (1, x) = 1 := by
  have h := d.law 1 1 x
  simpa using h

theorem overlap (d : Data G X A) (x : X) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => d.frame x z / d.frame y z) y :=
  d.property.overlap x

theorem action (d : Data G X A) (p : G × X) :
    ContinuousAt (fun q : G × X =>
      d.frame (p.1 • p.2) (q.1 • q.2) * d.act q / d.frame p.2 q.2) p :=
  d.property.action p

end Data

variable (G X A)

/-- The subgroup of changes of chosen points and local trivializations. A change of
point can be arbitrary. The remaining change of chart must be continuous. -/
def gauge : Subgroup (Data G X A) where
  carrier := {d | ∃ u : X → A, (∀ (g : G) x, d.act (g, x) = u x / u (g • x)) ∧
    ∀ x, ContinuousAt (fun z => d.frame x z / u z) x}
  one_mem' := ⟨1, fun _ _ => by simp [Data.act], fun _ => continuousAt_const⟩
  mul_mem' := by
    rintro d e ⟨u, hu, huc⟩ ⟨v, hv, hvc⟩
    refine ⟨u * v, fun g x => ?_, fun x => ?_⟩
    · change d.act _ * e.act _ = _
      rw [hu, hv]
      simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    · refine ((huc x).mul (hvc x)).congr (Eventually.of_forall fun z => ?_)
      change _ = d.frame x z * e.frame x z / (u z * v z)
      simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
      ac_rfl
  inv_mem' := by
    rintro d ⟨u, hu, huc⟩
    refine ⟨u⁻¹, fun g x => ?_, fun x => ?_⟩
    · change (d.act _)⁻¹ = _
      simp [hu, div_eq_mul_inv, mul_comm]
    · refine (huc x).inv.congr (Eventually.of_forall fun z => ?_)
      change _ = (d.frame x z)⁻¹ / (u z)⁻¹
      simp [div_eq_mul_inv, mul_comm]

/-- Equivariant principal bundle classes in local coordinates, with the abelian
group structure of tensor product, trivial bundle and dual bundle. -/
abbrev Classes := Data G X A ⧸ gauge G X A

variable {G X A}

/-- Pass from coordinates to the isomorphism class. -/
def classOf : Data G X A →* Classes G X A := QuotientGroup.mk' _

theorem classOf_eq_iff (d e : Data G X A) :
    classOf d = classOf e ↔
    ∃ u : X → A, (∀ (g : G) x, d.act (g, x) / e.act (g, x) = u x / u (g • x)) ∧
      ∀ x, ContinuousAt (fun z => d.frame x z / e.frame x z / u z) x :=
  QuotientGroup.eq_iff_div_mem

end TopComb.AbelianBundle
