module

public import TopComb.BurnsideRing.Congruences
public import TopComb.EquivariantHomotopy.StableStem.DegreeCongruence

/-!
# The Burnside ring and stable self-maps of `S⁰`

Let `G` be a finite group. A finite `G`-set `S` defines the element `I(S)` of the ring
`ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)` which is represented by the index map of an embedding of `S` in a complex
representation `V`; the degrees of this map are `deg I(S)^H = |S^H|`. This file contains the
isomorphism of the Burnside ring `A(G)` of finite `G`-sets with `ω₀ᴳ` (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, II.(8.4), pp. 156–157).

* `TopComb.stemIndex G S`: the element `I(S)`; it does not depend on the embedding
  (`TopComb.stemClass_indexMap`).
* `TopComb.range_stemGhostHom`: the degree functions of the elements of `ω₀ᴳ` are the functions of
  the image of the Burnside ring in `C(G)`; by the theorem of Dress they are described by the
  congruences `TopComb.BurnsideRing.DressCongruences`.
* `TopComb.burnsideStemEquiv : A(G) ≃+* ω₀ᴳ`: the isomorphism `[S] ↦ I(S)`.
* `TopComb.stemBasis`: the elements `I(G/H)` are a basis of the abelian group `ω₀ᴳ`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G]

/-! ### The index of a finite `G`-set -/

section Index

variable {S : Type} [MulAction G S] [Finite S]

variable (G S) in
/-- The embedding of a finite `G`-set `S` in the representation `ℂ ⊕ ℂ^S`. -/
def lineSetPoints : SeparatedPoints G S (TrivialLine G × SetRep S) :=
  (setPoints G S).inr fun _ _ ↦ rfl

variable (G S) in
/-- **The index `I(S) ∈ ω₀ᴳ` of a finite `G`-set** `S` (T. tom Dieck, *Transformation Groups*,
pp. 156–157), represented by the index map of the embedding of `S` in `ℂ ⊕ ℂ^S`. -/
def stemIndex : StableStem G := stemClass (lineSetPoints G S).indexMap

variable [Finite G]

/-- The degrees of an index map in a complex representation `V` are the numbers of fixed points. -/
theorem stemDegree_stemClass_indexMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (a : SeparatedPoints G S V) {H : Subgroup G} (hH : 0 < finrank ℝ (repFixed V H)) :
    stemDegree H (stemClass a.indexMap) = Nat.card (MulAction.fixedPointsSet H S) := by
  rw [stemDegree_stemClass hH]
  refine a.sphereFixedDegree_indexMap ?_
  obtain ⟨k, hk⟩ := even_finrank_repFixed (E := V) H
  omega

/-- **The degrees of `I(S)`** are `deg I(S)^H = |S^H|` (tom Dieck, p. 157). -/
theorem stemDegree_stemIndex (H : Subgroup G) :
    stemDegree H (stemIndex G S) = Nat.card (MulAction.fixedPointsSet H S) :=
  stemDegree_stemClass_indexMap (lineSetPoints G S)
    (zero_lt_two.trans_le (two_le_finrank_line (V := SetRep S) H))

/-- **The index does not depend on the embedding** (tom Dieck, p. 157): the index map of each
embedding of `S` in a complex representation `V` with `V^G ≠ 0`, for each radius, represents
`I(S)`. -/
theorem stemClass_indexMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (a : SeparatedPoints G S V) (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G))) :
    stemClass a.indexMap = stemIndex G S :=
  stableStem_ext fun H ↦ by
    rw [stemDegree_stemIndex, stemDegree_stemClass_indexMap a
      (hV.trans_le (Submodule.finrank_mono (repFixed_anti le_top)))]

theorem stemDegree_stemIndex_eq_mark (H : Subgroup G) :
    stemDegree H (stemIndex G S) = BurnsideRing.mark H (BurnsideRing.classOf S) := by
  rw [stemDegree_stemIndex, BurnsideRing.mark_classOf]

end Index

/-! ### The isomorphism -/

variable [Finite G]

variable (G) in
/-- The additive homomorphism `A(G) → ω₀ᴳ` with `[G/H] ↦ I(G/H)`. -/
def burnsideStemAddHom : BurnsideRing G →+ StableStem G :=
  BurnsideRing.lift fun o ↦ stemIndex G (G ⧸ o.out)

/-- The degrees of the image of `x ∈ A(G)` are the marks of `x`. -/
theorem stemDegree_burnsideStemAddHom (H : Subgroup G) (x : BurnsideRing G) :
    stemDegree H (burnsideStemAddHom G x) = BurnsideRing.mark H x := by
  have h : ((stemDegree H : StableStem G →+* ℤ) : StableStem G →+ ℤ).comp (burnsideStemAddHom G) =
      (BurnsideRing.mark H : BurnsideRing G →+ ℤ) := BurnsideRing.addHom_ext fun o ↦ by
    change stemDegree H (BurnsideRing.lift _ _) = BurnsideRing.mark H _
    rw [BurnsideRing.lift_orbitClass, stemDegree_stemIndex_eq_mark, BurnsideRing.classOf_quotient,
      OrbitType.mk_out]
  exact DFunLike.congr_fun h x

variable (G) in
/-- **The ring homomorphism** `I : A(G) → ω₀ᴳ`, `[S] ↦ I(S)` (tom Dieck, II.(8.4) and Exercise
II.(8.13).1). -/
def burnsideStemHom : BurnsideRing G →+* StableStem G where
  __ := burnsideStemAddHom G
  map_one' := stableStem_ext fun H ↦
    (stemDegree_burnsideStemAddHom H 1).trans (by rw [map_one, map_one])
  map_mul' x y := stableStem_ext fun H ↦ (stemDegree_burnsideStemAddHom H (x * y)).trans (by
    rw [map_mul, map_mul, ← stemDegree_burnsideStemAddHom, ← stemDegree_burnsideStemAddHom]
    rfl)

/-- `deg I(x)^H = φ_H(x)` for `x ∈ A(G)`. -/
theorem stemDegree_burnsideStemHom (H : Subgroup G) (x : BurnsideRing G) :
    stemDegree H (burnsideStemHom G x) = BurnsideRing.mark H x :=
  stemDegree_burnsideStemAddHom H x

/-- The homomorphism `A(G) → ω₀ᴳ` sends the class of a finite `G`-set `S` to its index `I(S)`. -/
theorem burnsideStemHom_classOf (S : Type) [MulAction G S] [Finite S] :
    burnsideStemHom G (BurnsideRing.classOf S) = stemIndex G S :=
  stableStem_ext fun H ↦ by rw [stemDegree_burnsideStemHom, stemDegree_stemIndex_eq_mark]

/-- The composition of `A(G) → ω₀ᴳ` with the degree map is the mark homomorphism `A(G) → C(G)`. -/
theorem stemGhostHom_burnsideStemHom (x : BurnsideRing G) :
    stemGhostHom G (burnsideStemHom G x) = BurnsideRing.ghostHom x :=
  funext fun o ↦ stemDegree_burnsideStemHom o.out x

/-- Each degree function is the mark function of an element of the Burnside ring. -/
theorem stemGhostHom_mem_range_ghostHom (z : StableStem G) :
    stemGhostHom G z ∈ (BurnsideRing.ghostHom : BurnsideRing G →+* _).range := by
  refine BurnsideRing.mem_of_downward
    (BurnsideRing.ghostHom : BurnsideRing G →+* _).range.toAddSubgroup
    (fun f ↦ ∃ w, stemGhostHom G w = f) ?_ _ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩ o - hmax
  obtain ⟨c, hc⟩ := weylCard_dvd_stemDegree w o.out fun L hL ↦ by
    rw [OrbitType.mk_out] at hL
    rw [← stemGhostHom_mk, hmax _ hL]
  refine ⟨BurnsideRing.ghostHom (c • BurnsideRing.orbitClass o), ⟨_, rfl⟩, ?_, fun o' h ↦ ?_,
    w - burnsideStemHom G (c • BurnsideRing.orbitClass o), ?_⟩
  · rw [stemGhostHom_apply, hc, map_zsmul, Pi.smul_apply, BurnsideRing.ghostHom_apply,
      BurnsideRing.mark_orbitClass, BurnsideRing.markBasis_out_self, smul_eq_mul,
      BurnsideRing.weylCard_out, mul_comm]
  · rw [map_zsmul, Pi.smul_apply, BurnsideRing.ghostHom_apply, BurnsideRing.mark_orbitClass,
      smul_eq_mul] at h
    exact BurnsideRing.markBasis_ne_zero_le (right_ne_zero_of_mul h)
  · rw [map_sub, stemGhostHom_burnsideStemHom]

/-- **The image of `ω₀ᴳ` in `C(G)`** is the image of the Burnside ring (tom Dieck, p. 157). -/
theorem range_stemGhostHom :
    (stemGhostHom G).range = (BurnsideRing.ghostHom : BurnsideRing G →+* _).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact stemGhostHom_mem_range_ghostHom z
  · rintro _ ⟨x, rfl⟩
    exact ⟨burnsideStemHom G x, stemGhostHom_burnsideStemHom x⟩

/-- **The congruences for the degrees** (tom Dieck, p. 157 and IV.(5.7)): a function `d ∈ C(G)` is
the degree function of a stable self-map of `S⁰` if and only if
`Σ_{w ∈ WH} d(⟨w⟩H) ≡ 0 mod |WH|` for all subgroups `H` of `G`. -/
theorem mem_range_stemGhostHom_iff (d : OrbitType G → ℤ) :
    d ∈ Set.range (stemGhostHom G) ↔ BurnsideRing.DressCongruences d := by
  rw [← BurnsideRing.mem_range_ghostHom_iff]
  exact SetLike.ext_iff.1 range_stemGhostHom d

theorem burnsideStemHom_bijective : Function.Bijective (burnsideStemHom G) := by
  refine ⟨fun x y h ↦ BurnsideRing.ghostHom_injective ?_, fun z ↦ ?_⟩
  · rw [← stemGhostHom_burnsideStemHom, h, stemGhostHom_burnsideStemHom]
  · obtain ⟨x, hx⟩ := stemGhostHom_mem_range_ghostHom z
    exact ⟨x, stemGhostHom_injective ((stemGhostHom_burnsideStemHom x).trans hx)⟩

variable (G) in
/-- **The Burnside ring of a finite group `G` is the ring of stable self-maps of `S⁰`**
(T. tom Dieck, *Transformation Groups*, II.(8.4), p. 157): the isomorphism of rings
`I : A(G) ≅ ω₀ᴳ`, `[S] ↦ I(S)`. -/
def burnsideStemEquiv : BurnsideRing G ≃+* StableStem G :=
  RingEquiv.ofBijective (burnsideStemHom G) burnsideStemHom_bijective

theorem burnsideStemEquiv_classOf (S : Type) [MulAction G S] [Finite S] :
    burnsideStemEquiv G (BurnsideRing.classOf S) = stemIndex G S := burnsideStemHom_classOf S

theorem stemDegree_burnsideStemEquiv (H : Subgroup G) (x : BurnsideRing G) :
    stemDegree H (burnsideStemEquiv G x) = BurnsideRing.mark H x := stemDegree_burnsideStemHom H x

variable (G) in
/-- **The basis** `(I(G/H))` of the abelian group `ω₀ᴳ`, indexed by the conjugacy classes `(H)` of
subgroups of the finite group `G`. -/
def stemBasis : Basis (OrbitType G) ℤ (StableStem G) :=
  BurnsideRing.basis.map (burnsideStemEquiv G).toAddEquiv.toIntLinearEquiv

theorem stemBasis_mk (H : Subgroup G) : stemBasis G (OrbitType.mk H) = stemIndex G (G ⧸ H) := by
  rw [stemBasis, Basis.map_apply, BurnsideRing.basis_apply_mk]
  exact burnsideStemEquiv_classOf (G ⧸ H)

/-! ### Properties of the index -/

section Properties

variable (S T : Type) [MulAction G S] [MulAction G T] [Finite S] [Finite T]

/-- `I(S ⊔ T) = I(S) + I(T)`. -/
theorem stemIndex_sum : stemIndex G (S ⊕ T) = stemIndex G S + stemIndex G T := by
  rw [← burnsideStemHom_classOf, BurnsideRing.classOf_sum, map_add, burnsideStemHom_classOf,
    burnsideStemHom_classOf]

/-- **The index is multiplicative** (tom Dieck, Exercise II.(8.13).1): `I(S × T) = I(S) I(T)`. -/
theorem stemIndex_prod : stemIndex G (S × T) = stemIndex G S * stemIndex G T := by
  rw [← burnsideStemHom_classOf, BurnsideRing.classOf_prod, map_mul, burnsideStemHom_classOf,
    burnsideStemHom_classOf]

/-- The index of a point is `1`. -/
theorem stemIndex_unit : stemIndex G Unit = 1 := by
  rw [← burnsideStemHom_classOf, BurnsideRing.classOf_unit, map_one]

/-- Two finite `G`-sets have the same index if and only if they are isomorphic. -/
theorem stemIndex_eq_iff : stemIndex G S = stemIndex G T ↔ Nonempty (GSetEquiv G S T) := by
  rw [← burnsideStemHom_classOf, ← burnsideStemHom_classOf,
    burnsideStemHom_bijective.injective.eq_iff, BurnsideRing.classOf_eq_classOf_iff]

end Properties

end TopComb
