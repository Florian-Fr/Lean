module

public import TopComb.Cech.AlexanderSpanierDouble

/-!
# Linked cochains of a relation

Let `r` be a relation between the elements of `U` and the points of `X`, let `A ⊆ X`, and let
`K, L` be the complexes on `U` of the tuples related to a point of `X` and to a point of `A`. A
tuple cochain `z` of `(K, L)` and a function `φ` of `n + 1` points of `X` are *linked*
(`TopComb.Cech.Dowker.Linked`) if they are linked in the double complex of the relation, with the
sign `(-1)^(n(n+1)/2)` of `TopComb.Cech.Dowker.linkSign`. With this sign the relation commutes with
connecting maps, and `φ` is linked with `(u₀, …, uₙ) ↦ φ(x(u₀), …, x(uₙ))` whenever the chosen
points `x(uᵢ)` of the tuples of `K` form small tuples.

* `Linked.add`, `Linked.smul`, `Linked.comap`: the relation is linear and functorial;
* `exists_linked_left`, `exists_linked_right`: every cocycle on one side is linked with a cocycle
  on the other side;
* `Linked.exists_eq_coboundary`, `Linked.exists_coboundary_eq`: linked cocycles are coboundaries
  together;
* `Linked.connecting`: the relation commutes with connecting maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.CechBorel

namespace TopComb.Cech.Dowker

universe u v

/-- **The sign** `(-1)^(n(n+1)/2)`. -/
def linkSign : ℕ → ℤ
  | 0 => 1
  | n + 1 => (-1) ^ (n + 1) * linkSign n

theorem linkSign_mul_self (n : ℕ) : linkSign n * linkSign n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [linkSign, mul_mul_mul_comm, ih, mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem linkSign_smul_smul {M : Type*} [AddCommGroup M] (n : ℕ) (m : M) :
    linkSign n • linkSign n • m = m := by
  rw [smul_smul, linkSign_mul_self, one_smul]

section Functoriality

variable {U X U' X' : Type*} {r : U → X → Prop} {r' : U' → X' → Prop} {A : Set X} {A' : Set X'}
  {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {g : U' → U} {f : X' → X}
  (hr : ∀ u x, r' u x → r (g u) (f x)) (hA : ∀ x ∈ A', f x ∈ A)

include hr in
theorem Related.map {p q : ℕ} {u : Fin p → U'} {x : Fin q → X'} (h : Related r' u x) :
    Related r (g ∘ u) (f ∘ x) :=
  fun i j => hr _ _ (h i j)

include hr in
theorem Small.map {q : ℕ} {x : Fin q → X'} (h : Small r' x) : Small r (f ∘ x) :=
  let ⟨v, hv⟩ := h
  ⟨g v, fun j => hr _ _ (hv j)⟩

/-- The pullback of functions of related pairs. -/
def pairComap {p q : ℕ} (c : pairCochains r A R M p q) : pairCochains r' A' R M p q :=
  cutPair (fun u x => c.1 (g ∘ u) (f ∘ x)) fun _ _ _ h => c.2.2 _ _ fun j => hA _ (h j)

/-- The pullback of functions of small tuples. -/
def smallComap {q : ℕ} (a : smallCochains r A R M q) : smallCochains r' A' R M q :=
  cutSmall (fun x => a.1 (f ∘ x)) fun _ _ h => a.2.2 _ fun j => hA _ (h j)

theorem pairComap_apply {p q : ℕ} (c : pairCochains r A R M p q) {u : Fin (p + 1) → U'}
    {x : Fin (q + 1) → X'} (h : Related r' u x) :
    (pairComap (r' := r') (g := g) hA c).1 u x = c.1 (g ∘ u) (f ∘ x) :=
  ite_eq_left h

theorem smallComap_apply {q : ℕ} (a : smallCochains r A R M q) {x : Fin (q + 1) → X'}
    (h : Small r' x) : (smallComap (r' := r') hA a).1 x = a.1 (f ∘ x) :=
  ite_eq_left h

include hr in
theorem pairComap_pairOfSmall {q : ℕ} (a : smallCochains r A R M q) :
    pairComap (g := g) hA (pairOfSmall r A R M q a) =
      pairOfSmall r' A' R M q (smallComap hA a) :=
  pairCochains_ext fun u x h => by
    rw [pairComap_apply hA _ h, pairOfSmall_apply _ (h.map hr), pairOfSmall_apply _ h,
      smallComap_apply hA _ h.small]

include hr in
theorem pairComap_pairLeft {p q : ℕ} (c : pairCochains r A R M p q) :
    pairComap (g := g) hA (pairLeft r A R M p q c) =
      pairLeft r' A' R M p q (pairComap (g := g) hA c) :=
  pairCochains_ext fun u x h => by
    rw [pairComap_apply hA _ h, pairLeft_apply _ (h.map hr), pairLeft_apply _ h]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg _ (pairComap_apply (g := g) hA c (h.comp_left i.succAbove)).symm

include hr in
theorem pairComap_pairRight {p q : ℕ} (c : pairCochains r A R M p q) :
    pairComap (g := g) hA (pairRight r A R M p q c) =
      pairRight r' A' R M p q (pairComap (g := g) hA c) :=
  pairCochains_ext fun u x h => by
    rw [pairComap_apply hA _ h, pairRight_apply _ (h.map hr), pairRight_apply _ h]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg _ (pairComap_apply (g := g) hA c (h.comp_right i.succAbove)).symm

/-- The pullback of functions of related pairs as a linear map. -/
def pairComapHom (p q : ℕ) : pairCochains r A R M p q →ₗ[R] pairCochains r' A' R M p q where
  toFun := pairComap (g := g) hA
  map_add' c c' := pairCochains_ext fun u x h => by
    rw [pairComap_apply hA _ h]
    exact (congrArg₂ (· + ·) (pairComap_apply hA c h) (pairComap_apply hA c' h)).symm
  map_smul' s c := pairCochains_ext fun u x h => by
    rw [pairComap_apply hA _ h]
    exact (congrArg (s • ·) (pairComap_apply hA c h)).symm

/-- The pullback of functions of small tuples as a linear map. -/
def smallComapHom (q : ℕ) : smallCochains r A R M q →ₗ[R] smallCochains r' A' R M q where
  toFun := smallComap hA
  map_add' a a' := smallCochains_ext fun x h => by
    rw [smallComap_apply hA _ h]
    exact (congrArg₂ (· + ·) (smallComap_apply hA a h) (smallComap_apply hA a' h)).symm
  map_smul' s a := smallCochains_ext fun x h => by
    rw [smallComap_apply hA _ h]
    exact (congrArg (s • ·) (smallComap_apply hA a h)).symm

end Functoriality

section Linked

variable {U X : Type u} {r : U → X → Prop} {A : Set X} {G : Type} [Group G] [Subsingleton G]
  [MulAction G U] {K L : PreAbstractSimplicialComplex U} {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R}

variable (r A) in
/-- **Functions that vanish on the small tuples of `A`.** -/
abbrev VanishesOn {M : Type*} [Zero M] {n : ℕ} (φ : (Fin n → X) → M) : Prop :=
  ∀ x, Small r x → (∀ j, x j ∈ A) → φ x = 0

variable (r) in
/-- **Functions whose coboundary vanishes on the small tuples.** -/
def IsCocycleOn {M : Type*} [AddCommGroup M] {n : ℕ} (φ : (Fin (n + 1) → X) → M) : Prop :=
  ∀ x : Fin (n + 2) → X, Small r x → AlexanderSpanier.coboundary φ x = 0

/-- **Linked cochains**: a tuple cochain `z` of `(K, L)` and a function `φ` of `n + 1` points that
vanishes on the small tuples of `A`, such that `z` and `(-1)^(n(n+1)/2) φ` are linked in the double
complex of the relation. -/
def Linked (h : IsDowkerPair r A K L) {n : ℕ} (z : cochains K L (trivialCoeff G M) n)
    (φ : (Fin (n + 1) → X) → M) : Prop :=
  ∃ hφ : VanishesOn r A φ, (double G R M h).Link (linkSign n • cutSmall (R := R) φ hφ) n 0
    (pairOfTuple G R M h n z)

variable {h : IsDowkerPair r A K L} {n : ℕ}

theorem Linked.vanishesOn {z : cochains K L (trivialCoeff G M) n} {φ : (Fin (n + 1) → X) → M}
    (hz : Linked h z φ) : VanishesOn r A φ :=
  hz.1

theorem Linked.add {z z' : cochains K L (trivialCoeff G M) n} {φ φ' : (Fin (n + 1) → X) → M}
    (hz : Linked h z φ) (hz' : Linked h z' φ') : Linked h (z + z') (φ + φ') := by
  obtain ⟨hφ, hz⟩ := hz
  obtain ⟨hφ', hz'⟩ := hz'
  have hs : VanishesOn r A (φ + φ') := fun x hx hA => by
    rw [Pi.add_apply, hφ x hx hA, hφ' x hx hA, add_zero]
  refine ⟨hs, ?_⟩
  rw [map_add, cutSmall_add hφ hφ' hs fun _ _ => rfl, smul_add]
  exact hz.add hz'

theorem Linked.smul {z : cochains K L (trivialCoeff G M) n} {φ : (Fin (n + 1) → X) → M} (s : R)
    (hz : Linked h z φ) : Linked h (s • z) (s • φ) := by
  obtain ⟨hφ, hz⟩ := hz
  have hs : VanishesOn r A (s • φ) := fun x hx hA => by
    rw [Pi.smul_apply, hφ x hx hA, smul_zero]
  refine ⟨hs, ?_⟩
  rw [map_smul, cutSmall_smul hφ hs fun _ _ => rfl, smul_comm]
  exact hz.smul s

/-- The relation depends only on the values of `φ` on small tuples. -/
theorem Linked.congr {z : cochains K L (trivialCoeff G M) n} {φ φ' : (Fin (n + 1) → X) → M}
    (hz : Linked h z φ) (e : ∀ x, Small r x → φ' x = φ x) : Linked h z φ' := by
  obtain ⟨hφ, hz⟩ := hz
  have hφ' : VanishesOn r A φ' := fun x hx hA => (e x hx).trans (hφ x hx hA)
  refine ⟨hφ', ?_⟩
  rwa [show cutSmall (R := R) φ' hφ' = cutSmall φ hφ from smallCochains_ext fun x hx => by
    rw [cutSmall_apply _ hx, cutSmall_apply _ hx, e x hx]]

/-- **The relation is functorial** for maps `g` and `f` of the two sets that preserve the
relations. -/
theorem Linked.comap {U' X' : Type u} {r' : U' → X' → Prop} {A' : Set X'} [MulAction G U']
    {K' L' : PreAbstractSimplicialComplex U'} {h' : IsDowkerPair r' A' K' L'} {g : U' → U}
    {f : X' → X} (hr : ∀ u x, r' u x → r (g u) (f x)) (hA : ∀ x ∈ A', f x ∈ A)
    {z : cochains K L (trivialCoeff G M) n} {φ : (Fin (n + 1) → X) → M} (hz : Linked h z φ)
    {z' : cochains K' L' (trivialCoeff G M) n}
    (e : ∀ u, Spans K' u → value z' u = value z (g ∘ u)) :
    Linked h' z' (AlexanderSpanier.pull f φ) := by
  obtain ⟨hφ, hz⟩ := hz
  have hφ' : VanishesOn r' A' (AlexanderSpanier.pull f φ) := fun x hx hA' =>
    hφ _ (hx.map hr) fun j => hA _ (hA' j)
  refine ⟨hφ', ?_⟩
  have key := hz.map (K' := double G R M h') (fun _ => smallComap hA)
    (fun _ _ => pairComap (g := g) hA) (fun _ => pairComap_pairOfSmall hr hA)
    (fun _ _ => pairComap_pairLeft hr hA) (fun _ _ => pairComap_pairRight hr hA)
  rw [show smallComap hA (linkSign n • cutSmall (R := R) φ hφ) = linkSign n • cutSmall _ hφ' from
    smallCochains_ext fun x hx => by
      rw [smallComap_apply hA _ hx]
      refine (congrArg (fun m : M => linkSign n • m) (cutSmall_apply hφ (hx.map hr))).trans ?_
      exact (congrArg (fun m : M => linkSign n • m) (cutSmall_apply hφ' hx)).symm] at key
  rwa [show pairComap (g := g) hA (pairOfTuple G R M h n z) = pairOfTuple G R M h' n z' from
    pairCochains_ext fun u x hx => by
      rw [pairComap_apply hA _ hx, pairOfTuple_apply h _ (hx.map hr), pairOfTuple_apply h' _ hx,
        e u (h'.spans hx)]] at key

/-- A function that is a cocycle on the small tuples gives a cocycle of the small cochains. -/
theorem smallCoboundary_cutSmall {φ : (Fin (n + 1) → X) → M} (hφ : VanishesOn r A φ)
    {x : Fin (n + 2) → X} (hx : Small r x) :
    (smallCoboundary r A R M n (cutSmall φ hφ)).1 x = AlexanderSpanier.coboundary φ x := by
  rw [smallCoboundary_apply _ hx]
  exact AlexanderSpanier.coboundary_congr fun i => cutSmall_apply hφ (hx.comp _)

variable (h) in
/-- **Every cocycle of the pair of complexes is linked with a function** that is a cocycle on the
small tuples. -/
theorem exists_linked_left (z : cochains K L (trivialCoeff G M) n)
    (hz : CechBorel.coboundary K L (trivialCoeff G M) n z = 0) :
    ∃ φ : (Fin (n + 1) → X) → M, IsCocycleOn r φ ∧ Linked h z φ := by
  obtain ⟨a, ha, hl⟩ := (double G R M h).exists_link_left z hz
  have hs : VanishesOn r A (linkSign n • a).1 := fun x _ hA => (linkSign n • a).2.2 x hA
  have e : cutSmall (R := R) (linkSign n • a).1 hs = linkSign n • a :=
    smallCochains_ext fun x hx => cutSmall_apply _ hx
  refine ⟨(linkSign n • a).1, fun x hx => ?_, hs, ?_⟩
  · rw [← smallCoboundary_cutSmall (R := R) hs hx, e, map_zsmul]
    exact (congrArg (fun b : smallCochains r A R M (n + 1) => linkSign n • b.1 x) ha).trans
      (smul_zero _)
  · rw [e, linkSign_smul_smul]
    exact hl

variable (h) in
/-- **Every function that is a cocycle on the small tuples is linked with a cocycle of the pair of
complexes**, if it vanishes on the small tuples of `A`. -/
theorem exists_linked_right {φ : (Fin (n + 1) → X) → M} (hφ : IsCocycleOn r φ)
    (hA : VanishesOn r A φ) : ∃ z : cochains K L (trivialCoeff G M) n,
      CechBorel.coboundary K L (trivialCoeff G M) n z = 0 ∧ Linked h z φ := by
  obtain ⟨z, hz, hl⟩ := (double G R M h).exists_link_right
    (linkSign n • cutSmall (R := R) φ hA) (by
      rw [map_zsmul, show (double G R M h).δA n (cutSmall φ hA) = 0 from
        smallCochains_ext fun x hx => (smallCoboundary_cutSmall hA hx).trans (hφ x hx), smul_zero])
  exact ⟨z, hz, hA, hl⟩

/-- In degree `0` a function linked with zero vanishes on the small tuples. -/
theorem Linked.eq_zero_left {φ : (Fin 1 → X) → M}
    (hz : Linked h (0 : cochains K L (trivialCoeff G M) 0) φ) (x) (hx : Small r x) : φ x = 0 := by
  obtain ⟨hφ, hz⟩ := hz
  have := (AugmentedDouble.eq_zero_iff_of_link_zero hz).2 rfl
  rw [linkSign, one_smul] at this
  rw [← cutSmall_apply (R := R) hφ hx, this]
  rfl

/-- In degree `0` a cochain linked with a function that vanishes on the small tuples is zero. -/
theorem Linked.eq_zero_right {φ : (Fin 1 → X) → M} {z : cochains K L (trivialCoeff G M) 0}
    (hz : Linked h z φ) (e : ∀ x, Small r x → φ x = 0) : z = 0 := by
  obtain ⟨hφ, hz⟩ := hz
  refine (AugmentedDouble.eq_zero_iff_of_link_zero hz).1 ?_
  rw [linkSign, one_smul]
  exact smallCochains_ext fun x hx => (cutSmall_apply hφ hx).trans (e x hx)

/-- **A function linked with a coboundary** is a coboundary on the small tuples. -/
theorem Linked.exists_eq_coboundary {φ : (Fin (n + 2) → X) → M}
    {b : cochains K L (trivialCoeff G M) n}
    (hz : Linked h (CechBorel.coboundary K L (trivialCoeff G M) n b) φ) :
    ∃ ψ : (Fin (n + 1) → X) → M, VanishesOn r A ψ ∧
      ∀ x, Small r x → φ x = AlexanderSpanier.coboundary ψ x := by
  obtain ⟨hφ, hz⟩ := hz
  obtain ⟨c, hc⟩ := AugmentedDouble.exists_eq_left_of_link (K := double G R M h) b hz
  have hψ : VanishesOn r A (linkSign (n + 1) • c).1 :=
    fun x _ hA => (linkSign (n + 1) • c).2.2 x hA
  refine ⟨(linkSign (n + 1) • c).1, hψ, fun x hx => ?_⟩
  have e : cutSmall (R := R) φ hφ = smallCoboundary r A R M n (linkSign (n + 1) • c) := by
    rw [map_zsmul, ← linkSign_smul_smul (n + 1) (cutSmall (R := R) φ hφ), hc]
    rfl
  rw [← cutSmall_apply (R := R) hφ hx, e, smallCoboundary_apply _ hx]

/-- **A cochain linked with a coboundary** is a coboundary. -/
theorem Linked.exists_coboundary_eq {φ : (Fin (n + 2) → X) → M}
    {z : cochains K L (trivialCoeff G M) (n + 1)} (hz : Linked h z φ) {ψ : (Fin (n + 1) → X) → M}
    (hψ : VanishesOn r A ψ) (e : ∀ x, Small r x → φ x = AlexanderSpanier.coboundary ψ x) :
    ∃ b, CechBorel.coboundary K L (trivialCoeff G M) n b = z := by
  obtain ⟨hφ, hz⟩ := hz
  have e' : linkSign (n + 1) • cutSmall (R := R) φ hφ =
      (double G R M h).δA n (linkSign (n + 1) • cutSmall ψ hψ) := by
    rw [map_zsmul]
    exact congrArg _ (smallCochains_ext fun x hx => (cutSmall_apply hφ hx).trans
      ((e x hx).trans (smallCoboundary_cutSmall hψ hx).symm))
  rw [e'] at hz
  obtain ⟨b, hb⟩ := AugmentedDouble.exists_eq_right_of_link _ hz
  exact ⟨b, hb.symm⟩

/-- **Linked cochains and connecting maps.** Let `L, N` be the parts of the complex `K` of a
relation `r` that belong to a set `A` of points and to the empty set. If a cocycle `z` of `(L, N)`
is linked with `φ`, if `b` is a cochain of `(K, N)` that extends `z`, and if `e` is a cochain of
`(K, L)` with `e = δb`, then `e` is linked with the coboundary of `φ`. -/
theorem Linked.connecting {N : PreAbstractSimplicialComplex U} {r' : U → X → Prop}
    (hr' : ∀ u x, r' u x ↔ r u x ∧ x ∈ A) (h : IsDowkerPair r A K L) (h₀ : IsDowkerPair r ∅ K N)
    {h' : IsDowkerPair r' ∅ L N} {z : cochains L N (trivialCoeff G M) n}
    {φ : (Fin (n + 1) → X) → M} (hz : Linked h' z φ) (hφ : IsCocycleOn r' φ)
    {b : cochains K N (trivialCoeff G M) n} (hb : ∀ u, Spans L u → value b u = value z u)
    {e : cochains K L (trivialCoeff G M) (n + 1)}
    (he : ∀ u, Spans K u →
      value e u = value (CechBorel.coboundary K N (trivialCoeff G M) n b) u) :
    Linked h e (AlexanderSpanier.coboundary φ) := by
  obtain ⟨hφ₀, hz⟩ := hz
  have hsmall : ∀ {q : ℕ} {x : Fin q → X}, Small r x → (∀ j, x j ∈ A) → Small r' x :=
    fun ⟨u, hu⟩ hA => ⟨u, fun j => (hr' u _).2 ⟨hu j, hA j⟩⟩
  have hrel : ∀ {p q : ℕ} {u : Fin p → U} {x : Fin q → X}, Related r u x → (∀ j, x j ∈ A) →
      Related r' u x := fun hu hA i j => (hr' _ _).2 ⟨hu i j, hA j⟩
  have hle : ∀ u x, r' u x → r (id u) (id x) := fun u x hu => ((hr' u x).1 hu).1
  have hemp : ∀ {q : ℕ} {φ : (Fin (q + 1) → X) → M}, VanishesOn r ∅ φ :=
    fun x _ hx => absurd (hx 0) (Set.notMem_empty _)
  have hδ : VanishesOn r A (AlexanderSpanier.coboundary φ) := fun x hx hA => hφ x (hsmall hx hA)
  refine ⟨hδ, ?_⟩
  have hι : ∀ x ∈ (∅ : Set X), id x ∈ A := fun x hx => absurd hx (Set.notMem_empty x)
  have hκ : ∀ x ∈ (∅ : Set X), id x ∈ (∅ : Set X) := fun x hx => hx
  have hid : ∀ u x, r u x → r (id u) (id x) := fun _ _ h => h
  have key := AugmentedDouble.Link.connecting (K := double G R M h₀) (K' := double G R M h)
    (K'' := double G R M h') (fun q => smallComapHom (f := id) hι q)
    (fun p q => pairComapHom (g := id) (f := id) hι p q)
    (fun _ => pairComap_pairOfSmall hid hι) (fun _ _ => pairComap_pairLeft hid hι)
    (fun _ _ => pairComap_pairRight hid hι)
    (fun p q c c' hc => pairCochains_ext fun u x hx => by
      have := congrArg (fun a : pairCochains r ∅ R M p q => a.1 u x) hc
      exact (pairComap_apply (g := id) (f := id) hι c hx).symm.trans
        (this.trans (pairComap_apply (g := id) (f := id) hι c' hx)))
    (fun q => smallComapHom (f := id) hκ q) (fun p q => pairComapHom (g := id) (f := id) hκ p q)
    (fun _ => pairComap_pairOfSmall hle hκ) (fun _ _ => pairComap_pairLeft hle hκ)
    (fun _ _ => pairComap_pairRight hle hκ)
    (fun p q c hc => ⟨cutPair c.1 fun u x hx hA => by
        have := congrArg (fun a : pairCochains r' ∅ R M p q => a.1 u x) hc
        exact (pairComap_apply (g := id) (f := id) hκ c (hrel hx hA)).symm.trans this,
      pairCochains_ext fun u x hx =>
        (pairComap_apply (g := id) (f := id) hι _ hx).trans (cutPair_apply _ hx)⟩)
    (fun p q c => ⟨cutPair c.1 fun u x _ hx => absurd (hx 0) (Set.notMem_empty _),
      pairCochains_ext fun u x hx => (pairComap_apply (g := id) (f := id) hκ _ hx).trans
        (cutPair_apply _ (hx.map hle))⟩)
    (a := linkSign n • cutSmall φ hemp) (b := linkSign n • cutSmall _ hδ)
    (by
      rw [map_zsmul, map_zsmul]
      refine congrArg _ (smallCochains_ext fun x hx => ?_)
      exact (smallComap_apply (f := id) hι _ hx).trans ((cutSmall_apply hδ hx).trans
        (smallCoboundary_cutSmall hemp hx).symm))
    (y := pairOfTuple G R M h' n z) (by
      rwa [map_zsmul, show smallComapHom (f := id) hκ n (cutSmall φ hemp) =
        cutSmall (R := R) φ hφ₀ from smallCochains_ext fun x hx =>
          (smallComap_apply (f := id) hκ _ hx).trans ((cutSmall_apply hemp (hx.map hle)).trans
            (cutSmall_apply hφ₀ hx).symm)])
    (t := pairOfTuple G R M h₀ n b)
    (pairCochains_ext fun u x hx => (pairComap_apply (g := id) (f := id) hκ _ hx).trans
      ((pairOfTuple_apply h₀ b (hx.map hle)).trans ((hb u (h'.spans hx)).trans
        (pairOfTuple_apply h' z hx).symm)))
    (pairRight_pairOfTuple h₀ b) (s := pairOfTuple G R M h (n + 1) e)
    ((pairCochains_ext fun u x hx => (pairComap_apply (g := id) (f := id) hι _ hx).trans
      ((pairOfTuple_apply h e hx).trans ((he u (h.spans hx)).trans
        (pairOfTuple_apply h₀ _ hx).symm))).trans (pairLeft_pairOfTuple h₀ b).symm)
  rwa [smul_smul] at key

end Linked

end TopComb.Cech.Dowker
