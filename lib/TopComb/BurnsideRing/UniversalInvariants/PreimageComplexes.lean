module

public import TopComb.AdditiveInvariant.Over.Induction
public import TopComb.TransformationGroups.TubeTheoremSectionsLift

/-!
# Finite `H`-complexes in finite `G`-complexes over `G/H`

Let `H` be a closed subgroup of a compact Lie group `G`, let `Z` be a finite `G`-complex and
`p : Z → G/H` a `G`-map. The fibre `W = p⁻¹(eH)` is an `H`-space with `G ×_H W ≅ Z`. It has the
structure of a finite `H`-complex: for a cell `Φ : G/K × Dⁿ → Z` the map `x ↦ p Φ(eK, x)` runs in
one orbit of the normalizer `NK` on `(G/H)^K`, hence it has the form `x ↦ γ(x) H`, where the groups
`γ(x)⁻¹ K γ(x)` do not depend on `x`; and `x ↦ γ(x)⁻¹ Φ(eK, x)` is the characteristic map of a cell
`H/K' × Dⁿ → W`.

This is the existence statement in the proof of T. tom Dieck, *Transformation Groups*, IV(1.21): the
inverse of the isomorphism `U(H; X) ≅ U(G; G ×_H X)` is given by the restriction of
`F : Z → G ×_H X` to the preimage of `H ×_H X ≅ X`.

* `exists_lift_normalizer`: maps of contractible spaces to `(G/H)^K` have the form
  `y ↦ n(y) g₀ H` with `n(y) ∈ NK`.
* `fibreSubMulAction p`: the `H`-space `p⁻¹(eH)`.
* `FiniteGComplex.fibre`: the finite `H`-complex `p⁻¹(eH)`; it has the same number of `n`-cells as
  `Z` (`FiniteCellData.fibre`).
* `UniversalAdditiveGroupOver.induceEquiv_symm_mk_restriction`: the inverse of the induction
  isomorphism.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

local notation "I" => unitInterval

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Maps to `(G/H)^K` are moved by the normalizer `NK`**: let `Y` be a contractible space with
hereditarily paracompact topology, for example a disc, and let `c` be a map from `Y` to `(G/H)^K`.
Then `c(y) = n(y) g₀ H` for a map `n` from `Y` to `NK` and an element `g₀` of `G`. The group `NK`
has finitely many orbits in `(G/H)^K`, so `c` runs in one of them. -/
theorem exists_lift_normalizer (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (hY : HereditarilyParacompact Y) {y₀ : Y} (k : C(Y × I, Y))
    (hk0 : ∀ y, k (y, 0) = y₀) (hk1 : ∀ y, k (y, 1) = y) (c : C(Y, G ⧸ H))
    (hc : ∀ y, ∀ a ∈ K, a • c y = c y) :
    ∃ (g₀ : G) (n : C(Y, G)), (∀ y, n y ∈ Subgroup.normalizer (K : Set G)) ∧
      ∀ y, ((n y * g₀ : G) : G ⧸ H) = c y := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  let N := Subgroup.normalizer (K : Set G)
  have hN : IsClosed (N : Set G) := Subgroup.isClosed_normalizer hK
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (c y₀)
  have hT : T2Space (G ⧸ H) := inferInstance
  -- `c` runs in the orbit of `c(y₀)`
  have horb : ∀ y, ∃ n : N, (n : G) • c y₀ = c y := by
    let F := fixedPointsNormalizer K H
    have : T2Space F := inferInstanceAs (T2Space {q : G ⧸ H // q ∈ F})
    have hfin : Finite (orbitRel.Quotient N F) := FiniteFixedOrbits.finite K H hK hH
    have hT2 : T2Space (orbitRel.Quotient N F) := t2Space_orbitRel_quotient
    let c' : Y → orbitRel.Quotient N F := fun y => Quotient.mk _ ⟨c y, hc y⟩
    have hc' : Continuous c' := continuous_quotient_mk'.comp (c.continuous.subtype_mk _)
    intro y
    have hcy : Continuous fun t : I => c' (k (y, t)) :=
      hc'.comp (k.continuous.comp (continuous_const.prodMk continuous_id))
    have h1 : c' (k (y, 1)) = c' (k (y, 0)) := hcy.isConst_of_preconnectedSpace 1 0
    rw [hk0, hk1] at h1
    obtain ⟨n, hn⟩ : ∃ n : N, n • (⟨c y₀, hc y₀⟩ : F) = ⟨c y, hc y⟩ := Quotient.exact h1
    exact ⟨n, congrArg Subtype.val hn⟩
  -- `L \ N → G/H`, `L n ↦ n⁻¹ c(y₀)`
  let L : Subgroup N := (stabilizer G (c y₀)).subgroupOf N
  have hL : IsClosed (L : Set N) :=
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const :
      IsClosed {g : G | g • c y₀ = c y₀}).preimage continuous_subtype_val
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  let j : orbitRel.Quotient L N → G ⧸ H :=
    Quotient.lift (s := orbitRel L N) (fun n => (n : G)⁻¹ • c y₀) (by
      rintro _ n ⟨l, rfl⟩
      change (((l : N) : G) * n)⁻¹ • c y₀ = (n : G)⁻¹ • c y₀
      have hl : ((l : N) : G) • c y₀ = c y₀ := l.2
      rw [mul_inv_rev, mul_smul]
      exact congrArg _ (inv_smul_eq_iff.2 hl.symm))
  have hjc : Continuous j := ((continuous_inv.comp continuous_subtype_val).smul
    continuous_const).quotient_lift _
  have hji : Function.Injective j := by
    intro p q h
    induction p using Quotient.inductionOn with | _ n => ?_
    induction q using Quotient.inductionOn with | _ m => ?_
    have h1 : (n : G)⁻¹ • c y₀ = (m : G)⁻¹ • c y₀ := h
    refine Quotient.sound (s := orbitRel L N) ⟨⟨n * m⁻¹, ?_⟩, by
      change n * m⁻¹ * m = n
      group⟩
    change ((n : G) * (m : G)⁻¹) • c y₀ = c y₀
    rw [mul_smul, ← h1, smul_inv_smul]
  have hje := hjc.isClosedEmbedding hji
  have hrange : ∀ y, c y ∈ range j := fun y => by
    obtain ⟨n, h⟩ := horb y
    refine ⟨Quotient.mk _ (n⁻¹ : N), Eq.trans ?_ h⟩
    change ((n : G)⁻¹)⁻¹ • c y₀ = _
    rw [inv_inv]
  let f : C(Y × I, orbitRel.Quotient L N) :=
    ⟨fun p => hje.isEmbedding.toHomeomorph.symm ⟨c (k p), hrange _⟩, by fun_prop⟩
  have hf : ∀ p, j (f p) = c (k p) := fun p =>
    congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply ⟨c (k p), hrange _⟩)
  have hLie := isFiniteDimRealLieGroup_subgroup_of_isClosed
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG N hN) L hL
  have hst : ∀ n : N, stabilizer L n = ⊥ := fun n => (Subgroup.eq_bot_iff_forall _).2 fun l hl =>
    Subtype.ext (mul_eq_right.1 (mem_stabilizer_iff.1 hl : (l : N) * n = n))
  obtain ⟨m, hm, -, -⟩ := exists_section_lift hLie (H := ⊥) isClosed_singleton hY
    (ContinuousMap.const Y (1 : N)) (fun _ => hst 1) f (fun y => hji (by
      rw [hf, hk0]
      change _ = ((1 : G)⁻¹) • c y₀
      rw [inv_one, one_smul])) fun y t => by
        obtain ⟨n, hn⟩ := Quotient.mk_surjective (f (y, t))
        rw [← hn, orbitStructure_mk, orbitTypeOf, hst]
  refine ⟨g₀, ⟨fun y => ((m (y, 1) : N) : G)⁻¹, by fun_prop⟩, fun y => inv_mem (m (y, 1)).2,
    fun y => ?_⟩
  have h := hf (y, 1)
  rw [← hm, hk1] at h
  refine Eq.trans ?_ h
  change _ = ((m (y, 1) : N) : G)⁻¹ • c y₀
  rw [← hg₀]
  rfl

/-! ### The cells of the fibre -/

/-- **Straightening a cell over `G/H`**: let `Φ : Dⁿ → (G/H)^K`. There are a closed subgroup `K'` of
`H` and a map `γ : Dⁿ → G` with `Φ(x) = γ(x) H` and `γ(x)⁻¹ K γ(x) = K'` for all `x`. -/
theorem exists_straightening (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {n : ℕ} (c : C(CubeDisk n, G ⧸ H))
    (hc : ∀ y, ∀ a ∈ K, a • c y = c y) :
    ∃ (K' : Subgroup H) (γ : C(CubeDisk n, G)), IsClosed (K' : Set H) ∧
      (∀ x, ((γ x : G) : G ⧸ H) = c x) ∧
        ∀ x (h : G), γ x * h * (γ x)⁻¹ ∈ K ↔ ∃ h' ∈ K', (h' : G) = h := by
  have := hG.isTopologicalGroup
  obtain ⟨g₀, m, hmN, hm⟩ := exists_lift_normalizer hG hH hK .of_metrizableSpace
    (y₀ := CubeDisk.center n)
    ((cubeContract n).comp ⟨fun p : CubeDisk n × I => (unitInterval.symm p.2, p.1), by fun_prop⟩)
    (fun y => by
      change cubeContract n (unitInterval.symm 0, y) = _
      rw [unitInterval.symm_zero, cubeContract_one])
    (fun y => by
      change cubeContract n (unitInterval.symm 1, y) = _
      rw [unitInterval.symm_one, cubeContract_zero]) c hc
  refine ⟨(K.comap (MulAut.conj g₀).toMonoidHom).comap H.subtype,
    ⟨fun x => m x * g₀, by fun_prop⟩,
    hK.preimage (f := fun h : H => g₀ * h * g₀⁻¹) (by fun_prop), hm, fun x h => ?_⟩
  have h1 : m x * g₀ * h * (m x * g₀)⁻¹ ∈ K ↔ g₀ * h * g₀⁻¹ ∈ K := by
    rw [Subgroup.mem_normalizer_iff.1 (hmN x) (g₀ * h * g₀⁻¹)]
    exact iff_of_eq (congrArg (· ∈ K) (by group))
  refine h1.trans ⟨fun hh => ?_, ?_⟩
  · have h2 : g₀ * h * g₀⁻¹ ∈ K := hh
    have h3 := hc (CubeDisk.center n) _
      ((Subgroup.mem_normalizer_iff.1 (hmN (CubeDisk.center n)) _).1 h2)
    rw [← hm] at h3
    have h4 : (m (CubeDisk.center n) * g₀)⁻¹ * (m (CubeDisk.center n) * (g₀ * h * g₀⁻¹) *
        (m (CubeDisk.center n))⁻¹ * (m (CubeDisk.center n) * g₀)) ∈ H := QuotientGroup.eq.1 h3.symm
    refine ⟨⟨h, ?_⟩, h2, rfl⟩
    convert h4 using 1
    group
  · rintro ⟨h', hh, rfl⟩
    exact hh

section Fibre

variable {H : Subgroup G} {Z : GSpaceCat.{u} G}

variable (H) in
/-- **The fibre `p⁻¹(eH)`** of a `G`-map `p : Z → G/H`, as an `H`-invariant subspace of `Z`. -/
def fibreSubMulAction (p : Z → G ⧸ H) (hp : ∀ (g : G) z, p (g • z) = g • p z) :
    SubMulAction H Z where
  carrier := {z | p z = ((1 : G) : G ⧸ H)}
  smul_mem' h z hz := by
    change p ((h : G) • z) = _
    rw [hp, show p z = _ from hz, MulAction.Quotient.smul_mk]
    exact QuotientGroup.eq.2 (by simp)

variable (H) in
/-- The `H`-space `p⁻¹(eH)`. -/
def fibreSpace (p : C(Z, G ⧸ H)) (hp : ∀ (g : G) z, p (g • z) = g • p z) : GSpaceCat.{u} H :=
  ⟨fibreSubMulAction H p hp⟩

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
  (p : C(Z, G ⧸ H)) (hp : ∀ (g : G) z, p (g • z) = g • p z)

section Cells

variable (D : FiniteCellData Z)

include hG hH hp in
/-- The straightening of the cells of `Z`. -/
theorem FiniteCellData.exists_straightening {n : ℕ} (i : D.ι n) :
    ∃ (K' : Subgroup H) (γ : C(CubeDisk n, G)), IsClosed (K' : Set H) ∧
      (∀ x, ((γ x : G) : G ⧸ H) = p (D.charMap i x)) ∧
        ∀ x (h : G), γ x * h * (γ x)⁻¹ ∈ D.isotropy i ↔ ∃ h' ∈ K', (h' : G) = h :=
  TopComb.exists_straightening hG hH (D.isClosed_isotropy i) (p.comp (D.charMap i)) fun y a ha => by
    change a • p (D.charMap i y) = p (D.charMap i y)
    rw [← hp, D.smul_charMap i a ha]

/-- **The cells of the fibre** `p⁻¹(eH)`: an `n`-cell `G/K × Dⁿ` of `Z` gives an `n`-cell
`H/K' × Dⁿ`. -/
def FiniteCellData.fibre : FiniteCellData (fibreSpace H p hp) :=
  have := hG.isTopologicalGroup
  let γ := fun {n} (i : D.ι n) => (D.exists_straightening hG hH p hp i).choose_spec.choose
  have hγ : ∀ {n} (i : D.ι n) x, ((γ i x : G) : G ⧸ H) = p (D.charMap i x) := fun i =>
    (D.exists_straightening hG hH p hp i).choose_spec.choose_spec.2.1
  have hK : ∀ {n} (i : D.ι n) x (h : G), γ i x * h * (γ i x)⁻¹ ∈ D.isotropy i ↔
      ∃ h' ∈ (D.exists_straightening hG hH p hp i).choose, (h' : G) = h := fun i =>
    (D.exists_straightening hG hH p hp i).choose_spec.choose_spec.2.2
  have hmem : ∀ {n} (i : D.ι n) x,
      p ((γ i x)⁻¹ • D.charMap i x) = ((1 : G) : G ⧸ H) := fun i x => by
    rw [hp, ← hγ, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
  have hH' : ∀ {n} (i : D.ι n) x (g : G), p (g • D.charMap i x) = ((1 : G) : G ⧸ H) →
      g * γ i x ∈ H := fun i x g h => by
    rw [hp, ← hγ, MulAction.Quotient.smul_mk] at h
    simpa using QuotientGroup.eq.1 h.symm
  { ι := D.ι
    finite := D.finite
    isotropy := fun i => (D.exists_straightening hG hH p hp i).choose
    isClosed_isotropy := fun i =>
      (D.exists_straightening hG hH p hp i).choose_spec.choose_spec.1
    charMap := fun i => ⟨fun x => ⟨(γ i x)⁻¹ • D.charMap i x, hmem i x⟩, by fun_prop⟩
    smul_charMap := fun i k hk x => Subtype.ext (by
      change (k : G) • (γ i x)⁻¹ • D.charMap i x = (γ i x)⁻¹ • D.charMap i x
      have h := D.smul_charMap i _ ((hK i x k).2 ⟨k, hk, rfl⟩) x
      rw [eq_inv_smul_iff, smul_smul, smul_smul]
      exact h)
    injective := fun {n i j g h x y} hx hy e => by
      have e' : (g : G) • (γ i x)⁻¹ • D.charMap i x = (h : G) • (γ j y)⁻¹ • D.charMap j y :=
        congrArg Subtype.val e
      rw [smul_smul, smul_smul] at e'
      obtain ⟨rfl, rfl, h3⟩ := D.injective hx hy e'
      refine ⟨rfl, rfl, ?_⟩
      obtain ⟨k, hk, hk'⟩ := (hK i x ((g : G)⁻¹ * h)).1 (by
        convert h3 using 1
        group)
      rwa [show g⁻¹ * h = k from Subtype.ext hk'.symm]
    dim_eq := fun {n m i j g h x y} hx hy e => by
      have e' : (g : G) • (γ i x)⁻¹ • D.charMap i x = (h : G) • (γ j y)⁻¹ • D.charMap j y :=
        congrArg Subtype.val e
      rw [smul_smul, smul_smul] at e'
      exact D.dim_eq hx hy e'
    exists_eq := fun z => by
      obtain ⟨n, i, g, x, hx, h⟩ := D.exists_eq z.1
      have hz : p (g • D.charMap i x) = ((1 : G) : G ⧸ H) := (congrArg p h).trans z.2
      refine ⟨n, i, ⟨_, hH' i x g hz⟩, x, hx, Subtype.ext ?_⟩
      change (g * γ i x) • (γ i x)⁻¹ • D.charMap i x = z.1
      rw [smul_smul, mul_inv_cancel_right, h]
    boundary := fun {n} i x hx => by
      obtain ⟨m, hm, j, g, y, hy, h⟩ := D.boundary i x hx
      have h' : ((γ i x)⁻¹ * g) • D.charMap j y = (γ i x)⁻¹ • D.charMap i x := by
        rw [mul_smul, h]
      refine ⟨m, hm, j, ⟨_, hH' j y _ ((congrArg p h').trans (hmem i x))⟩, y, hy, Subtype.ext ?_⟩
      change ((γ i x)⁻¹ * g * γ j y) • (γ j y)⁻¹ • D.charMap j y = (γ i x)⁻¹ • D.charMap i x
      rw [smul_smul, mul_inv_cancel_right, h'] }

end Cells

end Fibre

/-- **The finite `H`-complex `p⁻¹(eH)`** for a finite `G`-complex `Z` and a `G`-map `p : Z → G/H`,
where `H` is a closed subgroup of the compact Lie group `G`. -/
def FiniteGComplex.fibre [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} [CompactSpace H]
    (hH : IsClosed (H : Set G)) (Z : FiniteGComplex G) (p : C(Z.space, G ⧸ H))
    (hp : ∀ (g : G) z, p (g • z) = g • p z) : FiniteGComplex H :=
  have := Z.t2Space
  have : T2Space (fibreSpace H p hp) := inferInstanceAs (T2Space (fibreSubMulAction H p hp))
  (Z.cellData.fibre hG hH p hp).toComplex

/-- The underlying space of the finite `H`-complex `p⁻¹(eH)` is the subspace `p⁻¹(eH)` of `Z`. -/
theorem FiniteGComplex.fibre_space [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} [CompactSpace H]
    (hH : IsClosed (H : Set G)) (Z : FiniteGComplex G)
    (p : C(Z.space, G ⧸ H)) (hp : ∀ (g : G) z, p (g • z) = g • p z) :
    (Z.fibre hG hH p hp).space = fibreSpace H p hp := rfl

/-! ### The inverse of the induction isomorphism -/

namespace UniversalAdditiveGroupOver

variable [IsTopologicalGroup G] {H : Subgroup G} [CompactSpace H]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
  {X : GSpaceCat.{u} H} {Z : FiniteGComplex G} (F : Z.space ⟶ GSpaceCat.induce H X)

/-- **The preimage of `H ×_H X`** under `F : Z → G ×_H X`, a finite `H`-complex. -/
def preimageComplex : FiniteGComplex H :=
  Z.fibre hG hH ((ComponentClass.induceProj H X).comp F.toFun) fun g z =>
    (congrArg _ (F.map_smul g z)).trans (ComponentClass.induceProj_smul g _)

omit [CompactSpace G] [CompactSpace H] in
/-- A point `z` of `Z` lies in the finite `H`-complex `preimageComplex` if and only if `F(z)` lies
in `H ×_H X`. -/
theorem mem_preimage_iff (z : Z.space) :
    ComponentClass.induceProj H X (F.toFun z) = ((1 : G) : G ⧸ H) ↔
      ∃ x : X, F.toFun z = TwistedProduct.mk 1 x := by
  constructor
  · intro h
    obtain ⟨u, a, hu⟩ := TwistedProduct.mk_surjective (F.toFun z)
    rw [← hu, ComponentClass.induceProj_mk] at h
    have h2 : u ∈ H := by simpa using QuotientGroup.eq.1 h.symm
    refine ⟨(⟨u, h2⟩ : H) • a, hu.symm.trans ?_⟩
    rw [TwistedProduct.mk_one_smul, TwistedProduct.smul_mk, mul_one]
  · rintro ⟨x, h⟩
    rw [h, ComponentClass.induceProj_mk]

/-- The inclusion of the finite `H`-complex `F⁻¹(H ×_H X)` into `Z`. -/
def preimageInclusion : C((preimageComplex hG hH F).space, Z.space) :=
  ⟨fun z : fibreSubMulAction H _ _ => z.1, continuous_subtype_val⟩

theorem preimageInclusion_smul (h : H) (w : (preimageComplex hG hH F).space) :
    preimageInclusion hG hH F (h • w) = (h : G) • preimageInclusion hG hH F w := rfl

theorem preimageInclusion_injective : Function.Injective (preimageInclusion hG hH F) :=
  Subtype.val_injective

/-- The image of the inclusion is the preimage of `H ×_H X`. -/
theorem mem_range_preimageInclusion (z : Z.space) :
    z ∈ range (preimageInclusion hG hH F) ↔ ∃ x : X, F.toFun z = TwistedProduct.mk 1 x := by
  rw [← mem_preimage_iff]
  exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩

/-- **The restriction** `F⁻¹(H ×_H X) → H ×_H X ≅ X` of `F`: there is exactly one `H`-map `f` with
`F(z) = [e, f(z)]`. -/
theorem existsUnique_restriction : ∃! f : (preimageComplex hG hH F).space ⟶ X,
    ∀ w, F.toFun (preimageInclusion hG hH F w) = TwistedProduct.mk 1 (f.toFun w) := by
  have hιe := TwistedProduct.isClosedEmbedding_mk_one (A := X) hH
  have hq : ∀ w, F.toFun (preimageInclusion hG hH F w) ∈
      range fun a : X => (TwistedProduct.mk 1 a : TwistedProduct H X) := fun w => by
    obtain ⟨x, hx⟩ := (mem_range_preimageInclusion hG hH F _).1 ⟨w, rfl⟩
    exact ⟨x, hx.symm⟩
  let r : C((preimageComplex hG hH F).space, X) :=
    ⟨fun w => hιe.isEmbedding.toHomeomorph.symm ⟨_, hq w⟩,
      hιe.isEmbedding.toHomeomorph.symm.continuous.comp
        ((F.toFun.continuous.comp (preimageInclusion hG hH F).continuous).subtype_mk hq)⟩
  have hr : ∀ w, (TwistedProduct.mk 1 (r w) : TwistedProduct H X) =
      F.toFun (preimageInclusion hG hH F w) := fun w =>
    congrArg Subtype.val (hιe.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hq w⟩)
  refine ⟨⟨r, fun h w => hιe.injective ?_⟩, fun w => (hr w).symm, fun f hf => ?_⟩
  · change TwistedProduct.mk 1 (r (h • w)) = TwistedProduct.mk 1 (h • r w)
    rw [TwistedProduct.mk_one_smul, hr, hr, preimageInclusion_smul]
    exact F.map_smul _ _
  · exact GSpaceCat.hom_ext_apply fun w => hιe.injective ((hf w).symm.trans (hr w).symm)

/-- The restriction `F⁻¹(H ×_H X) → X` of `F : Z → G ×_H X`. -/
def restriction : (preimageComplex hG hH F).space ⟶ X :=
  (existsUnique_restriction hG hH F).choose

theorem restriction_spec (w : (preimageComplex hG hH F).space) :
    F.toFun (preimageInclusion hG hH F w) =
      TwistedProduct.mk 1 ((restriction hG hH F).toFun w) :=
  (existsUnique_restriction hG hH F).choose_spec.1 w

/-- **The inverse of the isomorphism `U(H; X) ≅ U(G; G ×_H X)`** (tom Dieck IV(1.21)) maps the class
of a finite `G`-complex `F : Z → G ×_H X` to the class of the finite `H`-complex
`F⁻¹(H ×_H X) → H ×_H X ≅ X`. -/
theorem induceEquiv_symm_mk_restriction [T2Space G] [FiniteFixedOrbits G] [FiniteFixedOrbits H] :
    (induceEquiv X hG hH).symm (mk F) = mk (restriction hG hH F) :=
  induceEquiv_symm_mk X hG hH F (restriction hG hH F) (preimageInclusion hG hH F)
    (preimageInclusion_smul hG hH F) (preimageInclusion_injective hG hH F)
    (restriction_spec hG hH F) fun z x h => (mem_range_preimageInclusion hG hH F z).2 ⟨x, h⟩

end UniversalAdditiveGroupOver

end TopComb
