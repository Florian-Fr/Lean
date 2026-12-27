module

public import TopComb.EquivariantGoreskyMacPherson.SummandAction
public import TopComb.PartitionLatticeRepresentation.InducedDecomposition

/-!
# The equivariant formula of Goresky and MacPherson for `c`-arrangements

Let a group `G` act linearly on `V` and permute the members of a `c`-arrangement `A`, `c ≥ 2`. Let
`R` be a commutative ring, and let `r ≥ 1` and `q = (c - 1) r`. Then the cohomology of the
complement `M` in degree `q` is a sum of induced representations

`H^q(M; R) ≅ ⨁_x Ind (det (V ⧸ W x) ⊗ H̃_{r-2}(Δ(x, ⊤); R))`,

where `x` runs over representatives of the orbits of the elements with `codim (W x) = c r`, the
induction is from the stabilizer of `x` to `G`, and `det (V ⧸ W x)` is the sign of the determinant
on the normal space. This is the statement on the cohomology of the complement in Section 2 of
P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*, for
actions of finite groups by orthogonal maps.

* `TopComb.FlatSystem.Symmetry`: a linear action that permutes the subspaces of a system.
* `TopComb.FlatSystem.Symmetry.cohomologyRep`: the action on the cohomology of the complement.
* `TopComb.FlatSystem.Symmetry.map_cohomologyRep`: the summands are permuted.
* `TopComb.FlatSystem.Symmetry.normalSign`, `TopComb.FlatSystem.Symmetry.intervalRep`: the
  character and the representation of the stabilizer.
* `TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv`: **the formula**.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 2.
* M. Goresky, R. MacPherson, *Stratified Morse Theory*, Springer, 1988, Part III.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module TauCeti Representation MulAction
open TopComb.PolyhedralProducts TopComb.MomentAngleRing TopComb.ConfigurationCohomology
open TopComb.PartitionRep

namespace TopComb.FlatSystem

open EquivariantGM

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem normalDet_eq_one (A : FlatSystem L V) {x : L} (g : V ≃L[ℝ] V)
    (hg : A.space x ≤ (A.space x).comap (g : V →ₗ[ℝ] V)) (h : g = 1) :
    A.normalDet x g hg = 1 := by
  subst h
  have h₁ : (A.space x).mapQ (A.space x) ((1 : V ≃L[ℝ] V) : V →ₗ[ℝ] V) hg = LinearMap.id :=
    (A.space x).mapQ_id
  rw [normalDet, h₁, LinearMap.det_id]

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem normalDet_eq_mul (A : FlatSystem L V) {x : L} {g g₁ g₂ : V ≃L[ℝ] V}
    (hg₁ : A.space x ≤ (A.space x).comap (g₁ : V →ₗ[ℝ] V))
    (hg₂ : A.space x ≤ (A.space x).comap (g₂ : V →ₗ[ℝ] V))
    (hg : A.space x ≤ (A.space x).comap (g : V →ₗ[ℝ] V)) (h : g = g₁ * g₂) :
    A.normalDet x g hg = A.normalDet x g₁ hg₁ * A.normalDet x g₂ hg₂ := by
  subst h
  rw [normalDet, normalDet, normalDet, ← LinearMap.det_comp]
  exact congrArg _ (Submodule.mapQ_comp _ _ _ _ _ hg₂ hg₁)

/-- **A linear action that permutes the subspaces of a system**: a group `G` acts on `V` by linear
automorphisms and on `L` by order automorphisms such that `g (W a) = W (g a)`. -/
structure Symmetry (A : FlatSystem L V) (G : Type) [Group G] where
  /-- the action on the lattice -/
  order : G →* (L ≃o L)
  /-- the action on the vector space -/
  linear : G →* (V ≃L[ℝ] V)
  /-- the linear maps permute the subspaces -/
  mem_iff : ∀ g a v, v ∈ A.space a ↔ linear g v ∈ A.space (order g a)

namespace Symmetry

variable {A : FlatSystem L V} {G : Type} [Group G] (σ : A.Symmetry G) (R : Type) [CommRing R]

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem order_mul_apply (g g' : G) (a : L) : σ.order (g * g') a = σ.order g (σ.order g' a) := by
  rw [map_mul]
  rfl

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem order_inv_apply_self (g : G) (a : L) : σ.order g⁻¹ (σ.order g a) = a := by
  rw [← order_mul_apply, inv_mul_cancel, map_one]
  rfl

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem codim_order (g : G) (a : L) : A.codim (σ.order g a) = A.codim a := by
  have h : A.space (σ.order g a) = (A.space a).map ((σ.linear g).toLinearEquiv : V →ₗ[ℝ] V) := by
    ext v
    constructor
    · intro hv
      refine ⟨(σ.linear g).symm v, (σ.mem_iff g a _).2 ?_, (σ.linear g).apply_symm_apply v⟩
      rwa [(σ.linear g).apply_symm_apply]
    · rintro ⟨w, hw, rfl⟩
      exact (σ.mem_iff g a w).1 hw
  rw [codim, codim, h, LinearEquiv.finrank_map_eq]

/-! ### The action on the cohomology -/

/-- **The representation of `G` on the cohomology of the complement**: `g` acts as the pullback
along `g⁻¹`. -/
def cohomologyRep (n : ℕ) :
    Representation R G (CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) n) where
  toFun g := A.pullLinear R (σ.mem_iff g⁻¹) n (σ.order g⁻¹).map_bot
  map_one' := LinearMap.ext fun z => by
    refine Eq.trans ?_ (degPull_id R n z)
    refine congrArg (fun f => degPull R f n z) (ContinuousMap.ext fun v => Subtype.ext ?_)
    change σ.linear 1⁻¹ v.1 = v.1
    rw [inv_one, map_one]
    rfl
  map_mul' g g' := LinearMap.ext fun z => by
    refine Eq.trans ?_ (degPull_comp R _ _ n z)
    refine congrArg (fun f => degPull R f n z) (ContinuousMap.ext fun v => Subtype.ext ?_)
    change σ.linear (g * g')⁻¹ v.1 = σ.linear g'⁻¹ (σ.linear g⁻¹ v.1)
    rw [mul_inv_rev, map_mul]
    rfl

theorem cohomologyRep_apply (n : ℕ) (g : G)
    (z : CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) n) :
    σ.cohomologyRep R n g z = A.pullLinear R (σ.mem_iff g⁻¹) n (σ.order g⁻¹).map_bot z := rfl

/-- The image of the cohomology of `A.upperOpen x` in the cohomology of the complement. -/
def summand (A : FlatSystem L V) (n : ℕ) (x : L) :
    Submodule R (CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) n) :=
  LinearMap.range (A.restrictCohomology R n (bot_le (a := x)))

theorem map_cohomologyRep_le (n : ℕ) (g : G) (x : L) :
    (summand R A n x).map (σ.cohomologyRep R n g) ≤ summand R A n (σ.order g x) := by
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨_, (A.pullLinear_restrictCohomology R (σ.mem_iff g⁻¹) n (σ.order g⁻¹).map_bot
    (σ.order_inv_apply_self g x) bot_le bot_le z).symm⟩

/-- **The summands are permuted**: `g` maps the image of the cohomology of `A.upperOpen x` onto the
image of the cohomology of `A.upperOpen (g x)`. This holds for every system of subspaces. -/
theorem map_cohomologyRep (n : ℕ) (g : G) (x : L) :
    (summand R A n x).map (σ.cohomologyRep R n g) = summand R A n (σ.order g x) := by
  refine le_antisymm (σ.map_cohomologyRep_le R n g x) fun z hz => ?_
  have h := σ.map_cohomologyRep_le R n g⁻¹ (σ.order g x) ⟨z, hz, rfl⟩
  rw [order_inv_apply_self] at h
  refine ⟨_, h, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-! ### The stabilizers -/

/-- The elements `x` of the lattice with `codim (W x) ∈ K`, with the action of `G`. -/
def Flats (_ : A.Symmetry G) (K : Set ℕ) : Type := {x : L // A.codim x ∈ K}

instance (K : Set ℕ) : Fintype (σ.Flats K) := Fintype.ofFinite {x : L // A.codim x ∈ K}

instance (K : Set ℕ) : DecidableEq (σ.Flats K) := Classical.decEq _

instance (K : Set ℕ) : MulAction G (σ.Flats K) where
  smul g x := ⟨σ.order g x.1, (σ.codim_order g x.1).symm ▸ x.2⟩
  one_smul x := Subtype.ext (by
    change σ.order 1 x.1 = x.1
    rw [map_one]
    rfl)
  mul_smul g g' x := Subtype.ext (σ.order_mul_apply g g' x.1)

variable {K : Set ℕ}

variable {σ} in
/-- The element of the lattice. -/
def Flats.point (x : σ.Flats K) : L := Subtype.val x

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem Flats.codim_point {σ : A.Symmetry G} (x : σ.Flats K) : A.codim x.point ∈ K := Subtype.prop x

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem point_smul (g : G) (x : σ.Flats K) : (g • x).point = σ.order g x.point := rfl

variable {σ}

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem order_eq_of_mem {x : σ.Flats K} (s : stabilizer G x) : σ.order s.1 x.point = x.point :=
  congrArg Subtype.val s.2

variable (σ)

/-- **The orientation character of the normal space**: the sign of the determinant of an element of
the stabilizer of `x` on `V ⧸ W x`. -/
def normalSign (x : σ.Flats K) : stabilizer G x →* ℤˣ :=
  MonoidHom.toHomUnits
    { toFun := fun s => (SignType.sign (A.normalDet x.point (σ.linear s.1)
        (A.le_comap_of_fixed (σ.mem_iff s.1) (order_eq_of_mem s))) : ℤ)
      map_one' := by
        refine (congrArg (fun a : ℝ => (SignType.sign a : ℤ))
          (A.normalDet_eq_one _ _ (map_one σ.linear))).trans ?_
        rw [sign_one]
        rfl
      map_mul' := fun s t => by
        refine (congrArg (fun a : ℝ => (SignType.sign a : ℤ)) (A.normalDet_eq_mul
          (A.le_comap_of_fixed (σ.mem_iff s.1) (order_eq_of_mem s))
          (A.le_comap_of_fixed (σ.mem_iff t.1) (order_eq_of_mem t)) _
            (map_mul σ.linear s.1 t.1))).trans ?_
        rw [sign_mul]
        exact map_mul SignType.castHom _ _ }

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem coe_normalSign (x : σ.Flats K) (s : stabilizer G x) :
    (σ.normalSign x s : ℤ) = SignType.sign (A.normalDet x.point (σ.linear s.1)
      (A.le_comap_of_fixed (σ.mem_iff s.1) (order_eq_of_mem s))) := rfl

/-- **The representation of the stabilizer** of `x` on the reduced homology of the order complex of
the open interval `(x, ⊤)`. -/
def intervalRep (x : σ.Flats K) (d : ℤ) :
    Representation R (stabilizer G x) (augCellHomology R R (nerve (Ioo x.point ⊤)) d) where
  toFun s := reducedHomologyMap R R
    (nerveMap (intervalMap (σ.order s.1) (order_eq_of_mem s)).monotone.functor) d
  map_one' := LinearMap.ext fun u => by
    refine Eq.trans ?_ (reducedHomologyMap_id R R d u)
    refine congrArg (fun f => reducedHomologyMap R R f d u) ?_
    ext n t i
    change σ.order 1 (t.obj i).1 = (t.obj i).1
    rw [map_one]
    rfl
  map_mul' s s' := LinearMap.ext fun u => by
    refine Eq.trans ?_ (reducedHomologyMap_comp R R _ _ d u).symm
    refine congrArg (fun f => reducedHomologyMap R R f d u) ?_
    ext n t i
    exact σ.order_mul_apply s.1 s'.1 (t.obj i).1

omit [Fintype L] [FiniteDimensional ℝ V] in
theorem intervalRep_apply (x : σ.Flats K) (d : ℤ) (s : stabilizer G x)
    (u : augCellHomology R R (nerve (Ioo x.point ⊤)) d) :
    σ.intervalRep R x d s u = reducedHomologyMap R R
      (nerveMap (intervalMap (σ.order s.1) (order_eq_of_mem s)).monotone.functor) d u := rfl

/-! ### The formula -/

variable {c : ℕ} [IsCoatomistic L]

/-- **The summand of `x` as a representation of the stabilizer**: it is the reduced homology
`H̃_d(Δ(x, ⊤); R)`, `d = r - 2`, multiplied with the orientation character of the normal space of
`W x`. -/
theorem exists_summandEquiv (h : A.IsCArrangement c) (htop : A.space ⊤ = ⊤) (hc : 2 ≤ c) {q r : ℕ}
    (hq : q + r = c * r) (hr : 1 ≤ r) (x : σ.Flats K) (hx : A.codim x.point = c * r) {d : ℤ}
    (hd : d + 2 = r) :
    ∃ E : augCellHomology R R (nerve (Ioo x.point ⊤)) d ≃ₗ[R] summand R A q x.point,
      ∀ (s : stabilizer G x) u, σ.cohomologyRep R q s.1 (E u).1 =
        (E (characterTwist (σ.normalSign x) (σ.intervalRep R x d) s u)).1 := by
  classical
  have hx' : x.point < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h' => ?_
    have h₁ := hx
    rw [h', codim, htop, finrank_top, Nat.sub_self] at h₁
    exact (Nat.mul_pos (by lia : 0 < c) hr).ne h₁
  obtain ⟨E, hE⟩ := h.exists_summandEquiv R htop hc hq hx' hx hd
  have hinj := h.injective_restrictCohomology R htop hc hq hx
  refine ⟨E ≪≫ₗ LinearEquiv.ofInjective _ hinj, fun s u => ?_⟩
  change A.pullLinear R (σ.mem_iff s.1⁻¹) q (σ.order s.1⁻¹).map_bot
    (A.restrictCohomology R q bot_le (E u)) = A.restrictCohomology R q bot_le (E _)
  have hs : σ.order s.1⁻¹ x.point = x.point := order_eq_of_mem s⁻¹
  rw [A.pullLinear_restrictCohomology R (σ.mem_iff s.1⁻¹) q (σ.order s.1⁻¹).map_bot hs bot_le
    bot_le]
  refine congrArg _ ?_
  have h₁ : σ.intervalRep R x d s⁻¹ (σ.intervalRep R x d s u) = u := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have h₂ := hE (σ.order s.1⁻¹) (σ.linear s.1⁻¹) (σ.mem_iff s.1⁻¹) hs
    (σ.intervalRep R x d s u)
  have h₃ : σ.normalSign x s⁻¹ = σ.normalSign x s := by rw [map_inv, Int.units_inv_eq_self]
  have h₄ : A.pullLinear R (σ.mem_iff s.1⁻¹) q hs (E u) =
      (σ.normalSign x s⁻¹ : ℤ) • E (σ.intervalRep R x d s u) := by
    refine Eq.trans ?_ h₂
    exact congrArg (fun w => A.pullLinear R (σ.mem_iff s.1⁻¹) q hs (E w)) h₁.symm
  rw [h₄, h₃, characterTwist_apply, Units.smul_def, map_zsmul]

/-- **The equivariant formula of Goresky and MacPherson for `c`-arrangements.** Let a group `G` act
linearly on `V` and permute the subspaces of a `c`-arrangement, `c ≥ 2`. Let `R` be a commutative
ring, `r ≥ 1` and `q = (c - 1) r`. The representation of `G` on the cohomology `H^q(M; R)` of the
complement is the direct sum of the representations that are induced from the stabilizers of the
elements `x` with `codim (W x) = c r`, one for every orbit. The representation of the stabilizer of
`x` is the reduced homology `H̃_{r-2}(Δ(x, ⊤); R)`, multiplied with the sign of the determinant on
the normal space `V ⧸ W x`. -/
theorem exists_sum_ind_equiv (h : A.IsCArrangement c) (htop : A.space ⊤ = ⊤) (hc : 2 ≤ c)
    {q r : ℕ} (hq : q + r = c * r) (hr : 1 ≤ r)
    [DecidableEq (orbitRel.Quotient G (σ.Flats {c * r}))] :
    ∃ e : (DirectSum (orbitRel.Quotient G (σ.Flats {c * r})) fun ω =>
        IndV (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist (σ.normalSign (PermutedProjections.orbitRep ω))
            (σ.intervalRep R (PermutedProjections.orbitRep ω) (r - 2 : ℤ)))) ≃ₗ[R]
        CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) q,
      ∀ g z, e (Representation.directSum (fun ω : orbitRel.Quotient G (σ.Flats {c * r}) =>
        ind (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist (σ.normalSign (PermutedProjections.orbitRep ω))
            (σ.intervalRep R (PermutedProjections.orbitRep ω) (r - 2 : ℤ)))) g z) =
          σ.cohomologyRep R q g (e z) := by
  choose E hE using fun x : σ.Flats {c * r} => σ.exists_summandEquiv R h htop hc hq hr x
    x.codim_point (sub_add_cancel (r : ℤ) 2)
  have hint : DirectSum.IsInternal fun x : σ.Flats {c * r} => summand R A q x.point := by
    let _ : DecidableEq {x : L // A.codim x = c * r} :=
      (inferInstance : DecidableEq (σ.Flats {c * r}))
    exact h.isInternal_cohomology R htop hc hq
  exact exists_sum_ind_equiv_of_isInternal hint (fun g x => σ.map_cohomologyRep_le R q g x.point)
    (fun x => characterTwist (σ.normalSign x) (σ.intervalRep R x (r - 2 : ℤ))) E hE

end Symmetry

end TopComb.FlatSystem
