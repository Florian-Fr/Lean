module

public import TopComb.BurnsideRing.PowerOperations.SymmetricGroups

/-!
# Elements of `A(S_n)` are determined by their operations

An element `a ∈ A(S_n)` gives the operation `b ↦ a · b` on the Burnside rings `A(G)` of all finite
groups `G`. We show that `a` is determined by these operations (`ext_symmetricAction`). Therefore
the formulas of T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.21), for the
operations `∘` and `*` on the groups `A(S_n)` follow from the two formulas
`(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)` and `(a₁ * a₂) · b = a₁ · (a₂ · b)`.

For an `S_n`-set `M` and a `G`-set `Z`, a point `[m, z]` of `(M × Z^n)/S_n` has a support, the image
of `z : {0, …, n - 1} → Z` (`PowerQuotient.support`). By induction on `|Z|` the numbers of fixed
points of all `(M × Z^n)/S_n` determine the numbers of fixed points with support `Z`. For a subgroup
`G = H` of `S_n` and `Z = {0, …, n - 1}` the latter is `|M^H|`.
-/

@[expose] public section

noncomputable section

open MulAction Equiv Set

namespace TopComb

namespace PowerQuotient

variable {K ι M X : Type*} [Group K] [MulAction K M] {ρ : K →* Perm ι}

/-- The support of a point `[m, z]` of `(M × X^ι)/K`: the image of `z : ι → X`. -/
def support (y : PowerQuotient ρ M X) : Set X :=
  Quotient.lift (fun p => range p.2) (fun p q hpq => by
    obtain ⟨k, -, h⟩ : ∃ k : K, q.1 = k • p.1 ∧ ∀ i, q.2 (ρ k i) = p.2 i := hpq
    have : p.2 = q.2 ∘ ρ k := funext fun i => (h i).symm
    rw [this, EquivLike.range_comp]) y

/-- The support of `[m, z]` is the image of `z`. -/
lemma support_mk (m : M) (z : ι → X) : (mk m z : PowerQuotient ρ M X).support = range z := rfl

/-- The map `(M × X^ι)/K → (M × Y^ι)/K` induced by `f : X → Y`. -/
def map {Y : Type*} (f : X → Y) : PowerQuotient ρ M X → PowerQuotient ρ M Y :=
  Quotient.map (fun p => (p.1, f ∘ p.2)) fun _ _ ⟨k, h1, h2⟩ =>
    ⟨k, h1, fun i => congrArg f (h2 i)⟩

/-- The induced map sends `[m, z]` to `[m, f ∘ z]`. -/
lemma map_mk {Y : Type*} (f : X → Y) (m : M) (z : ι → X) :
    map f (mk m z : PowerQuotient ρ M X) = mk m (f ∘ z) := rfl

/-- An injective map `f : X → Y` induces an injective map `(M × X^ι)/K → (M × Y^ι)/K`. -/
lemma map_injective {Y : Type*} {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (map f : PowerQuotient ρ M X → PowerQuotient ρ M Y) := by
  intro y y' h
  obtain ⟨m, z, rfl⟩ := mk_surjective y
  obtain ⟨m', z', rfl⟩ := mk_surjective y'
  rw [map_mk, map_mk, mk_eq_mk] at h
  obtain ⟨k, h1, h2⟩ := h
  exact mk_eq_mk.2 ⟨k, h1, fun i => hf (h2 i)⟩

/-- The support of the image of `y` under the map induced by `f` is the image under `f` of the
support of `y`. -/
lemma support_map {Y : Type*} (f : X → Y) (y : PowerQuotient ρ M X) :
    (map f y).support = f '' y.support := by
  obtain ⟨m, z, rfl⟩ := mk_surjective y
  rw [map_mk, support_mk, support_mk, range_comp]

variable (G : Type*) [Group G] [MulAction G X]

/-- The number of `G`-fixed points of `(M × X^ι)/K` with support `A`. -/
def fixedCount (ρ : K →* Perm ι) (M : Type*) [MulAction K M] (A : Set X) : ℕ :=
  Nat.card {y : PowerQuotient ρ M X // (∀ g : G, g • y = y) ∧ y.support = A}

/-- The support of a fixed point is invariant under `G`. -/
lemma smul_mem_support {y : PowerQuotient ρ M X} (hy : ∀ g : G, g • y = y) (g : G) {x : X}
    (hx : x ∈ y.support) : g • x ∈ y.support := by
  rw [← hy g]
  obtain ⟨m, z, rfl⟩ := mk_surjective y
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i, rfl⟩

/-- There are no fixed points with a support which is not `G`-invariant. -/
lemma fixedCount_eq_zero {A : Set X} {g : G} {x : X} (hx : x ∈ A) (hg : g • x ∉ A) :
    fixedCount G ρ M A = 0 := by
  have : IsEmpty {y : PowerQuotient ρ M X // (∀ g : G, g • y = y) ∧ y.support = A} :=
    ⟨fun ⟨_, hy, hA⟩ => hg (hA ▸ smul_mem_support G hy g (hA ▸ hx))⟩
  exact Nat.card_of_isEmpty

/-- The fixed points with support an invariant subset `A` are the fixed points of `(M × A^ι)/K`
with full support. -/
lemma fixedCount_subMulAction (A : SubMulAction G X) :
    fixedCount G ρ M (A : Set X) = fixedCount G ρ M (univ : Set A) := by
  symm
  have hmap : ∀ (g : G) (y : PowerQuotient ρ M A),
      map (Subtype.val : A → X) (g • y) = g • map (Subtype.val : A → X) y := fun g y => by
    obtain ⟨m, z, rfl⟩ := mk_surjective y
    rfl
  have hinj := map_injective (ρ := ρ) (M := M) (Subtype.val_injective : Function.Injective
    (Subtype.val : A → X))
  refine Nat.card_congr (Equiv.ofBijective (fun y => ⟨map Subtype.val y.1, fun g => by
    rw [← hmap, y.2.1 g], by rw [support_map, y.2.2, image_univ, Subtype.range_coe]⟩) ⟨?_, ?_⟩)
  · intro y y' h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  · rintro ⟨y, hy, hA⟩
    obtain ⟨m, z, rfl⟩ := mk_surjective y
    have hz : ∀ i, z i ∈ A := fun i => (hA ▸ mem_range_self i : z i ∈ (A : Set X))
    let y' : PowerQuotient ρ M A := mk m fun i => ⟨z i, hz i⟩
    have h' : map Subtype.val y' = mk m z := rfl
    refine ⟨⟨y', fun g => hinj (by rw [hmap, h', hy g]), ?_⟩, Subtype.ext h'⟩
    refine (image_injective.2 Subtype.val_injective) ?_
    rw [← support_map, h', hA, image_univ, Subtype.range_coe]

/-- The fixed points are counted by their supports. -/
lemma card_fixed_eq_sum [Finite M] [Finite ι] [Finite X] [Fintype (Set X)] :
    Nat.card {y : PowerQuotient ρ M X // ∀ g : G, g • y = y} =
      ∑ A : Set X, fixedCount G ρ M A := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
    fun y : {y : PowerQuotient ρ M X // ∀ g : G, g • y = y} => y.1.support), Nat.card_sigma]
  exact Finset.sum_congr rfl fun A _ => Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun y : PowerQuotient ρ M X => ∀ g : G, g • y = y) (fun y => y.support = A))

/-- If `(M × Z^ι)/K` and `(M' × Z^ι)/K` have the same number of `G`-fixed points for all finite
`G`-sets `Z`, then they have the same number of fixed points with support `Z`. -/
lemma fixedCount_univ_eq {M' : Type*} [MulAction K M'] [Finite M] [Finite M'] [Finite ι]
    {G : Type} [Group G] (h : ∀ (Z : Type) [MulAction G Z] [Finite Z],
      Nat.card {y : PowerQuotient ρ M Z // ∀ g : G, g • y = y} =
        Nat.card {y : PowerQuotient ρ M' Z // ∀ g : G, g • y = y})
    (Z : Type) [MulAction G Z] [Finite Z] :
    fixedCount G ρ M (univ : Set Z) = fixedCount G ρ M' (univ : Set Z) := by
  classical
  induction hn : Nat.card Z using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    have := Fintype.ofFinite (Set Z)
    have h1 := h Z
    rw [card_fixed_eq_sum, card_fixed_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ univ),
      ← Finset.add_sum_erase _ (fun A => fixedCount G ρ M' A) (Finset.mem_univ univ)] at h1
    refine Nat.add_right_cancel (h1.trans (congrArg _ (Finset.sum_congr rfl fun A hA => ?_)))
    by_cases hinv : ∀ (g : G) (x : Z), x ∈ A → g • x ∈ A
    · let B : SubMulAction G Z := ⟨A, fun g x hx => hinv g x hx⟩
      have hlt : Nat.card B < n := by
        rw [← hn]
        exact Finite.card_subtype_lt (p := (· ∈ A)) (Set.ne_univ_iff_exists_notMem A |>.1
          (Finset.ne_of_mem_erase hA)).choose_spec
      have := ih _ hlt B rfl
      rw [← fixedCount_subMulAction, ← fixedCount_subMulAction] at this
      exact this.symm
    · push Not at hinv
      obtain ⟨g, x, hx, hg⟩ := hinv
      rw [fixedCount_eq_zero G hx hg, fixedCount_eq_zero G hx hg]

/-- For a subgroup `H` of `S_n` the `H`-fixed points of `(M × {0, …, n - 1}^n)/S_n` with full
support are the points of `M^H`. -/
lemma fixedCount_fin {n : ℕ} (M : Type*) [MulAction (Perm (Fin n)) M]
    (H : Subgroup (Perm (Fin n))) :
    fixedCount H (MonoidHom.id (Perm (Fin n))) M (univ : Set (Fin n)) =
      Nat.card (fixedPointsSet H M) := by
  symm
  have hsmul : ∀ (g : H) (m : M), g • (mk m id : PowerQuotient (MonoidHom.id (Perm (Fin n))) M
      (Fin n)) = mk ((g : Perm (Fin n)) • m) id := fun g m =>
    (mk_smul (ρ := MonoidHom.id (Perm (Fin n))) (g : Perm (Fin n)) m id).symm
  have hmk : ∀ m m' : M, (mk m id : PowerQuotient (MonoidHom.id (Perm (Fin n))) M (Fin n)) =
      mk m' id ↔ m = m' := fun m m' => by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    obtain ⟨k, h1, h2⟩ := mk_eq_mk.1 h
    have hk : k = 1 := Equiv.ext fun i => h2 i
    rw [h1, hk, one_smul]
  refine Nat.card_congr (Equiv.ofBijective (fun m => ⟨mk m.1 id, fun g =>
    (hsmul g m.1).trans (congrArg (mk · id) (m.2 g.1 g.2)), by rw [support_mk, range_id]⟩)
    ⟨fun m m' h => ?_, ?_⟩)
  · exact Subtype.ext ((hmk _ _).1 (congrArg Subtype.val h))
  · rintro ⟨y, hy, hA⟩
    obtain ⟨m, z, rfl⟩ := mk_surjective y
    have hz : Function.Bijective z :=
      Finite.surjective_iff_bijective.1 (range_eq_univ.1 hA)
    let σ : Perm (Fin n) := Equiv.ofBijective z hz
    have h1 : (mk m z : PowerQuotient (MonoidHom.id (Perm (Fin n))) M (Fin n)) = mk (σ • m) id :=
      (mk_smul (ρ := MonoidHom.id (Perm (Fin n))) σ m id).symm
    refine ⟨⟨σ • m, fun g hg => ?_⟩, Subtype.ext h1.symm⟩
    have := hy ⟨g, hg⟩
    rw [h1] at this
    exact (hmk _ _).1 ((hsmul ⟨g, hg⟩ _).symm.trans this)

end PowerQuotient

namespace BurnsideRing

open PowerQuotient

variable {n : ℕ}

/-- The fixed points of the subgroup `H ≤ H` are the points fixed by all elements of `H`. -/
lemma card_fixedPointsSet_top (H Y : Type*) [Group H] [MulAction H Y] :
    Nat.card (fixedPointsSet (⊤ : Subgroup H) Y) = Nat.card {y : Y // ∀ g : H, g • y = y} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun hy g => hy g (Subgroup.mem_top g), fun hy g _ => hy g⟩)

/-- Two finite `S_n`-sets whose classes define the same operations on the Burnside rings of all
finite groups have the same class. -/
lemma classOf_eq_of_symmetricAction {M M' : Type*} [MulAction (Perm (Fin n)) M]
    [MulAction (Perm (Fin n)) M'] [Finite M] [Finite M']
    (h : ∀ (G : Type) [Group G] [Finite G] (b : BurnsideRing G),
      symmetricAction (r := n) b (classOf M) = symmetricAction (r := n) b (classOf M')) :
    (classOf M : BurnsideRing (Perm (Fin n))) = classOf M' := by
  refine ext_mark fun H => ?_
  rw [mark_classOf, mark_classOf, ← fixedCount_fin, ← fixedCount_fin]
  refine congrArg _ (fixedCount_univ_eq (fun Z _ _ => ?_) (Fin n))
  have h1 := congrArg (mark (⊤ : Subgroup H)) (h H (classOf Z))
  rw [symmetricAction_classOf, symmetricAction_classOf, mark_classOf, mark_classOf,
    Nat.cast_inj] at h1
  rwa [card_fixedPointsSet_top, card_fixedPointsSet_top] at h1

/-- **Elements of `A(S_n)` are determined by their operations** `b ↦ a · b` on the Burnside rings
of all finite groups. -/
theorem ext_symmetricAction {a a' : BurnsideRing (Perm (Fin n))}
    (h : ∀ (G : Type) [Group G] [Finite G] (b : BurnsideRing G),
      symmetricAction b a = symmetricAction b a') : a = a' := by
  rw [eq_classOf_sub_classOf a, eq_classOf_sub_classOf a', sub_eq_sub_iff_add_eq_add,
    ← classOf_sum, ← classOf_sum]
  refine classOf_eq_of_symmetricAction fun G _ _ b => ?_
  have := h G b
  rw [eq_classOf_sub_classOf a, eq_classOf_sub_classOf a', map_sub, map_sub,
    sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, ← classOf_sum, ← classOf_sum] at this
  exact this

end BurnsideRing

end TopComb
