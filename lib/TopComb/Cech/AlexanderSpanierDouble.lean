module

public import TopComb.AlexanderSpanier.Cochains
public import TopComb.Cech.AlexanderSpanierLink
public import TopComb.CechBorel.Cohomology

/-!
# The double complex of a relation

Let `r` be a relation between the elements of `U` and the points of `X`, and let `A ⊆ X`. A tuple
`u = (u₀, …, uₚ)` and a tuple `x = (x₀, …, x_q)` are *related* if `r (uᵢ) (xⱼ)` holds for all
`i, j`. The functions `c (u; x)` on the related pairs of tuples that vanish if all `xⱼ` lie in `A`
form a double complex (C. H. Dowker, *Homology groups of relations*, Ann. of Math. 56 (1952)). For
the relation `x ∈ V` between the points of `X` and the members `V` of a covering it connects the
cochains of the nerve of the covering with functions of several points of `X`.

* `TopComb.Cech.Dowker.pairCochains r A p q`: the functions of related pairs, extended by zero;
* `TopComb.Cech.Dowker.smallCochains r A q`: the functions of *small* tuples `x`, that is of tuples
  related to one element of `U`, extended by zero;
* `TopComb.Cech.Dowker.IsDowkerPair r A K L`: the tuples of the complexes `K` and `L` on the vertex
  set `U` are the tuples related to a point of `X`, and to a point of `A`;
* `TopComb.Cech.Dowker.double`: **the augmented double complex** of `smallCochains r A` and of the
  tuple cochains of the pair `(K, L)`, with exact rows and columns.

**Exactness.** For small `x` choose `s(x) ∈ U` related to all `xⱼ`; then
`(d w)(u; x) = c (u; x) - (d c)(s(x), u; x)` for `w (u; x) = c (s(x), u; x)`. In the other
direction insert a point related to all `uᵢ`, chosen in `A` whenever there is such a point in `A`.
This choice preserves the condition on `A`, so that no exact sequence of pairs is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.CechBorel

namespace TopComb.Cech.Dowker

universe u v

section Related

variable {U X : Type*} (r : U → X → Prop)

/-- **Related tuples**: all entries of `u` are related to all entries of `x`. -/
def Related {p q : ℕ} (u : Fin p → U) (x : Fin q → X) : Prop :=
  ∀ i j, r (u i) (x j)

variable {r}

theorem Related.comp_left {p p' q : ℕ} {u : Fin p → U} {x : Fin q → X} (h : Related r u x)
    (e : Fin p' → Fin p) : Related r (u ∘ e) x :=
  fun i j => h (e i) j

theorem Related.comp_right {p q q' : ℕ} {u : Fin p → U} {x : Fin q → X} (h : Related r u x)
    (e : Fin q' → Fin q) : Related r u (x ∘ e) :=
  fun i j => h i (e j)

theorem Related.cons_left {p q : ℕ} {u : Fin p → U} {x : Fin q → X} (h : Related r u x) {v : U}
    (hv : ∀ j, r v (x j)) : Related r (Fin.cons v u : Fin (p + 1) → U) x :=
  fun i j => Fin.cases (hv j) (fun i => h i j) i

theorem Related.cons_right {p q : ℕ} {u : Fin p → U} {x : Fin q → X} (h : Related r u x) {y : X}
    (hy : ∀ i, r (u i) y) : Related r u (Fin.cons y x : Fin (q + 1) → X) :=
  fun i j => Fin.cases (hy i) (fun j => h i j) j

variable (r) in
/-- **Small tuples**: all entries are related to one element of `U`. -/
def Small {q : ℕ} (x : Fin q → X) : Prop := ∃ v, ∀ j, r v (x j)

theorem Small.comp {q q' : ℕ} {x : Fin q → X} (h : Small r x) (e : Fin q' → Fin q) :
    Small r (x ∘ e) :=
  h.imp fun _ h j => h (e j)

theorem Related.small {p q : ℕ} {u : Fin (p + 1) → U} {x : Fin q → X} (h : Related r u x) :
    Small r x :=
  ⟨u 0, h 0⟩

end Related

section Cochains

variable {U X : Type*} (r : U → X → Prop) (A : Set X) (R : Type*) [CommRing R] (M : Type*)
  [AddCommGroup M] [Module R M]

/-- **Functions of related pairs** of a `(p+1)`-tuple in `U` and a `(q+1)`-tuple in `X`, extended
by zero, that vanish if the second tuple lies in `A`. -/
def pairCochains (p q : ℕ) :
    Submodule R ((Fin (p + 1) → U) → (Fin (q + 1) → X) → M) where
  carrier := {c | (∀ u x, ¬ Related r u x → c u x = 0) ∧ ∀ u x, (∀ j, x j ∈ A) → c u x = 0}
  add_mem' {a b} ha hb := ⟨fun u x h => by
    rw [Pi.add_apply, Pi.add_apply, ha.1 u x h, hb.1 u x h, add_zero], fun u x h => by
    rw [Pi.add_apply, Pi.add_apply, ha.2 u x h, hb.2 u x h, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' s a ha := ⟨fun u x h => by
    rw [Pi.smul_apply, Pi.smul_apply, ha.1 u x h, smul_zero], fun u x h => by
    rw [Pi.smul_apply, Pi.smul_apply, ha.2 u x h, smul_zero]⟩

/-- **Functions of small tuples** of `X`, extended by zero, that vanish on the tuples of `A`. -/
def smallCochains (q : ℕ) : Submodule R ((Fin (q + 1) → X) → M) where
  carrier := {a | (∀ x, ¬ Small r x → a x = 0) ∧ ∀ x, (∀ j, x j ∈ A) → a x = 0}
  add_mem' {a b} ha hb := ⟨fun x h => by
    rw [Pi.add_apply, ha.1 x h, hb.1 x h, add_zero], fun x h => by
    rw [Pi.add_apply, ha.2 x h, hb.2 x h, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' s a ha := ⟨fun x h => by
    rw [Pi.smul_apply, ha.1 x h, smul_zero], fun x h => by
    rw [Pi.smul_apply, ha.2 x h, smul_zero]⟩

variable {r A R M}

theorem pairCochains_ext {p q : ℕ} {c c' : pairCochains r A R M p q}
    (h : ∀ u x, Related r u x → c.1 u x = c'.1 u x) : c = c' :=
  Subtype.ext <| funext fun u => funext fun x => by
    by_cases hr : Related r u x
    · exact h u x hr
    · rw [c.2.1 u x hr, c'.2.1 u x hr]

theorem smallCochains_ext {q : ℕ} {a a' : smallCochains r A R M q}
    (h : ∀ x, Small r x → a.1 x = a'.1 x) : a = a' :=
  Subtype.ext <| funext fun x => by
    by_cases hs : Small r x
    · exact h x hs
    · rw [a.2.1 x hs, a'.2.1 x hs]

open Classical in
/-- **Cutting off a function outside the related pairs**, for a function that vanishes on the
tuples of `A`. -/
def cutPair {p q : ℕ} (f : (Fin (p + 1) → U) → (Fin (q + 1) → X) → M)
    (hf : ∀ u x, Related r u x → (∀ j, x j ∈ A) → f u x = 0) : pairCochains r A R M p q :=
  ⟨fun u x => if Related r u x then f u x else 0, fun _ _ h => ite_eq_right h, fun u x h =>
    (ite_eq_right_iff (p := Related r u x)).2 fun hr => hf u x hr h⟩

theorem cutPair_apply {p q : ℕ} {f : (Fin (p + 1) → U) → (Fin (q + 1) → X) → M}
    (hf : ∀ u x, Related r u x → (∀ j, x j ∈ A) → f u x = 0) {u : Fin (p + 1) → U}
    {x : Fin (q + 1) → X} (h : Related r u x) :
    (cutPair (R := R) f hf).1 u x = f u x :=
  ite_eq_left h

open Classical in
/-- **Cutting off a function outside the small tuples**, for a function that vanishes on the small
tuples of `A`. -/
def cutSmall {q : ℕ} (f : (Fin (q + 1) → X) → M)
    (hf : ∀ x, Small r x → (∀ j, x j ∈ A) → f x = 0) : smallCochains r A R M q :=
  ⟨fun x => if Small r x then f x else 0, fun _ h => ite_eq_right h, fun x h =>
    (ite_eq_right_iff (p := Small r x)).2 fun hr => hf x hr h⟩

theorem cutSmall_apply {q : ℕ} {f : (Fin (q + 1) → X) → M}
    (hf : ∀ x, Small r x → (∀ j, x j ∈ A) → f x = 0) {x : Fin (q + 1) → X} (h : Small r x) :
    (cutSmall (R := R) f hf).1 x = f x :=
  ite_eq_left h

theorem cutPair_add {p q : ℕ} {f g k : (Fin (p + 1) → U) → (Fin (q + 1) → X) → M}
    (hf : ∀ u x, Related r u x → (∀ j, x j ∈ A) → f u x = 0)
    (hg : ∀ u x, Related r u x → (∀ j, x j ∈ A) → g u x = 0)
    (hk : ∀ u x, Related r u x → (∀ j, x j ∈ A) → k u x = 0)
    (h : ∀ u x, Related r u x → k u x = f u x + g u x) :
    cutPair (R := R) k hk = cutPair f hf + cutPair g hg :=
  pairCochains_ext fun u x hr => (cutPair_apply hk hr).trans ((h u x hr).trans
    (congrArg₂ (· + ·) (cutPair_apply (R := R) hf hr) (cutPair_apply (R := R) hg hr)).symm)

theorem cutPair_smul {p q : ℕ} {s : R} {f k : (Fin (p + 1) → U) → (Fin (q + 1) → X) → M}
    (hf : ∀ u x, Related r u x → (∀ j, x j ∈ A) → f u x = 0)
    (hk : ∀ u x, Related r u x → (∀ j, x j ∈ A) → k u x = 0)
    (h : ∀ u x, Related r u x → k u x = s • f u x) :
    cutPair (R := R) k hk = s • cutPair f hf :=
  pairCochains_ext fun u x hr => (cutPair_apply hk hr).trans ((h u x hr).trans
    (congrArg (s • ·) (cutPair_apply (R := R) hf hr)).symm)

theorem cutSmall_add {q : ℕ} {f g k : (Fin (q + 1) → X) → M}
    (hf : ∀ x, Small r x → (∀ j, x j ∈ A) → f x = 0)
    (hg : ∀ x, Small r x → (∀ j, x j ∈ A) → g x = 0)
    (hk : ∀ x, Small r x → (∀ j, x j ∈ A) → k x = 0) (h : ∀ x, Small r x → k x = f x + g x) :
    cutSmall (R := R) k hk = cutSmall f hf + cutSmall g hg :=
  smallCochains_ext fun x hr => (cutSmall_apply hk hr).trans ((h x hr).trans
    (congrArg₂ (· + ·) (cutSmall_apply (R := R) hf hr) (cutSmall_apply (R := R) hg hr)).symm)

theorem cutSmall_smul {q : ℕ} {s : R} {f k : (Fin (q + 1) → X) → M}
    (hf : ∀ x, Small r x → (∀ j, x j ∈ A) → f x = 0)
    (hk : ∀ x, Small r x → (∀ j, x j ∈ A) → k x = 0) (h : ∀ x, Small r x → k x = s • f x) :
    cutSmall (R := R) k hk = s • cutSmall f hf :=
  smallCochains_ext fun x hr => (cutSmall_apply hk hr).trans ((h x hr).trans
    (congrArg (s • ·) (cutSmall_apply (R := R) hf hr)).symm)

theorem coboundary_eq_zero_of_forall {n : ℕ} {f : (Fin n → X) → M} {x : Fin (n + 1) → X}
    (h : ∀ i, f (x ∘ Fin.succAbove i) = 0) : AlexanderSpanier.coboundary f x = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [h i, smul_zero]

variable (r A R M)

/-- The differential `d` of the functions of related pairs, in the direction of `U`. -/
def pairLeft (p q : ℕ) : pairCochains r A R M p q →ₗ[R] pairCochains r A R M (p + 1) q where
  toFun c := cutPair (fun u x => AlexanderSpanier.coboundary (fun u' => c.1 u' x) u)
    fun _ x _ h => coboundary_eq_zero_of_forall fun _ => c.2.2 _ x h
  map_add' c c' := cutPair_add _ _ _ fun u x _ =>
    congrFun (AlexanderSpanier.coboundary_add (fun u' => c.1 u' x) fun u' => c'.1 u' x) u
  map_smul' s c := cutPair_smul _ _ fun u x _ =>
    congrFun (AlexanderSpanier.coboundary_smul s fun u' => c.1 u' x) u

/-- The differential `D` of the functions of related pairs, in the direction of `X`. -/
def pairRight (p q : ℕ) : pairCochains r A R M p q →ₗ[R] pairCochains r A R M p (q + 1) where
  toFun c := cutPair (fun u x => AlexanderSpanier.coboundary (c.1 u) x)
    fun u _ _ h => coboundary_eq_zero_of_forall fun _ => c.2.2 u _ fun _ => h _
  map_add' c c' := cutPair_add _ _ _ fun u x _ =>
    congrFun (AlexanderSpanier.coboundary_add (c.1 u) (c'.1 u)) x
  map_smul' s c := cutPair_smul _ _ fun u x _ =>
    congrFun (AlexanderSpanier.coboundary_smul s (c.1 u)) x

/-- The coboundary of the functions of small tuples. -/
def smallCoboundary (q : ℕ) : smallCochains r A R M q →ₗ[R] smallCochains r A R M (q + 1) where
  toFun a := cutSmall (AlexanderSpanier.coboundary a.1)
    fun _ _ h => coboundary_eq_zero_of_forall fun _ => a.2.2 _ fun _ => h _
  map_add' a a' := cutSmall_add _ _ _ fun x _ =>
    congrFun (AlexanderSpanier.coboundary_add a.1 a'.1) x
  map_smul' s a := cutSmall_smul _ _ fun x _ =>
    congrFun (AlexanderSpanier.coboundary_smul s a.1) x

/-- The augmentation `(ε a)(u₀; x) = a x`. -/
def pairOfSmall (q : ℕ) : smallCochains r A R M q →ₗ[R] pairCochains r A R M 0 q where
  toFun a := cutPair (fun _ x => a.1 x) fun _ x _ h => a.2.2 x h
  map_add' _ _ := cutPair_add _ _ _ fun _ _ _ => rfl
  map_smul' _ _ := cutPair_smul _ _ fun _ _ _ => rfl

variable {r A R M}

theorem pairLeft_apply {p q : ℕ} (c : pairCochains r A R M p q) {u : Fin (p + 2) → U}
    {x : Fin (q + 1) → X} (h : Related r u x) :
    (pairLeft r A R M p q c).1 u x = AlexanderSpanier.coboundary (fun u' => c.1 u' x) u :=
  ite_eq_left h

theorem pairRight_apply {p q : ℕ} (c : pairCochains r A R M p q) {u : Fin (p + 1) → U}
    {x : Fin (q + 2) → X} (h : Related r u x) :
    (pairRight r A R M p q c).1 u x = AlexanderSpanier.coboundary (c.1 u) x :=
  ite_eq_left h

theorem smallCoboundary_apply {q : ℕ} (a : smallCochains r A R M q) {x : Fin (q + 2) → X}
    (h : Small r x) : (smallCoboundary r A R M q a).1 x = AlexanderSpanier.coboundary a.1 x :=
  ite_eq_left h

theorem pairOfSmall_apply {q : ℕ} (a : smallCochains r A R M q) {u : Fin 1 → U}
    {x : Fin (q + 1) → X} (h : Related r u x) : (pairOfSmall r A R M q a).1 u x = a.1 x :=
  ite_eq_left h

/-- The coboundaries in the two directions commute. -/
theorem coboundary_comm {p q : ℕ} (c : (Fin p → U) → (Fin q → X) → M) (u : Fin (p + 1) → U)
    (x : Fin (q + 1) → X) :
    AlexanderSpanier.coboundary (fun u' => AlexanderSpanier.coboundary (c u') x) u =
      AlexanderSpanier.coboundary (fun x' => AlexanderSpanier.coboundary (c · x') u) x := by
  simp only [AlexanderSpanier.coboundary, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem pairLeft_pairLeft {p q : ℕ} (c : pairCochains r A R M p q) :
    pairLeft r A R M (p + 1) q (pairLeft r A R M p q c) = 0 :=
  pairCochains_ext fun u x h => by
    rw [pairLeft_apply _ h, AlexanderSpanier.coboundary_congr fun i =>
      pairLeft_apply c (h.comp_left _)]
    exact congrFun (AlexanderSpanier.coboundary_coboundary fun u' => c.1 u' x) u

theorem pairRight_pairRight {p q : ℕ} (c : pairCochains r A R M p q) :
    pairRight r A R M p (q + 1) (pairRight r A R M p q c) = 0 :=
  pairCochains_ext fun u x h => by
    rw [pairRight_apply _ h, AlexanderSpanier.coboundary_congr fun i =>
      pairRight_apply c (h.comp_right _)]
    exact congrFun (AlexanderSpanier.coboundary_coboundary (c.1 u)) x

theorem pairLeft_pairRight {p q : ℕ} (c : pairCochains r A R M p q) :
    pairLeft r A R M p (q + 1) (pairRight r A R M p q c) =
      pairRight r A R M (p + 1) q (pairLeft r A R M p q c) :=
  pairCochains_ext fun u x h => by
    rw [pairLeft_apply _ h, pairRight_apply _ h]
    refine (AlexanderSpanier.coboundary_congr (φ := fun u' => (pairRight r A R M p q c).1 u' x)
      fun i => pairRight_apply c (h.comp_left _)).trans ((coboundary_comm c.1 u x).trans ?_)
    exact (AlexanderSpanier.coboundary_congr fun i => pairLeft_apply c (h.comp_right _)).symm

theorem pairRight_pairOfSmall {q : ℕ} (a : smallCochains r A R M q) :
    pairRight r A R M 0 q (pairOfSmall r A R M q a) =
      pairOfSmall r A R M (q + 1) (smallCoboundary r A R M q a) :=
  pairCochains_ext fun u x h => by
    rw [pairRight_apply _ h, pairOfSmall_apply _ h, smallCoboundary_apply _ h.small]
    exact AlexanderSpanier.coboundary_congr fun i => pairOfSmall_apply a (h.comp_right _)

theorem pairLeft_pairOfSmall {q : ℕ} (a : smallCochains r A R M q) :
    pairLeft r A R M 0 q (pairOfSmall r A R M q a) = 0 :=
  pairCochains_ext fun u x h => by
    rw [pairLeft_apply _ h, AlexanderSpanier.coboundary_congr (ψ := fun _ => a.1 x) fun i =>
      pairOfSmall_apply a (h.comp_left _)]
    simp [AlexanderSpanier.coboundary, Fin.sum_univ_succ]

theorem pairOfSmall_injective (q : ℕ) : Function.Injective (pairOfSmall r A R M q) :=
  fun a a' h => smallCochains_ext fun x ⟨v, hv⟩ => by
    have hr : Related r (fun _ : Fin 1 => v) x := fun _ => hv
    rw [← pairOfSmall_apply a hr, ← pairOfSmall_apply a' hr, h]

/-- **The columns are exact in positive degrees**: insert an element of `U` related to `x`. -/
theorem exists_pairLeft_eq {p q : ℕ} (c : pairCochains r A R M (p + 1) q)
    (hc : pairLeft r A R M (p + 1) q c = 0) : ∃ w, pairLeft r A R M p q w = c := by
  classical
  let f : (Fin (p + 1) → U) → (Fin (q + 1) → X) → M := fun u x =>
    if h : Small r x then c.1 (Fin.cons h.choose u) x else 0
  have hf : ∀ u x, (h : Small r x) → f u x = c.1 (Fin.cons h.choose u) x :=
    fun _ _ h => dite_eq_left h
  refine ⟨cutPair f fun u x hr h => ?_, pairCochains_ext fun u x h => ?_⟩
  · rw [hf u x hr.small]
    exact c.2.2 _ x h
  · have hs := h.small
    have h' : Related r (Fin.cons hs.choose u : Fin (p + 3) → U) x :=
      h.cons_left hs.choose_spec
    have h₀ := congrFun (congrFun (congrArg Subtype.val hc) (Fin.cons hs.choose u)) x
    rw [pairLeft_apply _ h', AlexanderSpanier.coboundary_cons] at h₀
    rw [pairLeft_apply _ h]
    refine Eq.trans ?_ (sub_eq_zero.1 h₀).symm
    exact AlexanderSpanier.coboundary_congr fun i =>
      (cutPair_apply _ (h.comp_left _)).trans (hf _ x hs)

/-- **The columns are exact at the augmentation.** -/
theorem exists_pairOfSmall_eq {q : ℕ} (c : pairCochains r A R M 0 q)
    (hc : pairLeft r A R M 0 q c = 0) : ∃ a, pairOfSmall r A R M q a = c := by
  classical
  let f : (Fin (q + 1) → X) → M := fun x =>
    if h : Small r x then c.1 (fun _ => h.choose) x else 0
  have hf : ∀ x, (h : Small r x) → f x = c.1 (fun _ => h.choose) x := fun _ h => dite_eq_left h
  refine ⟨cutSmall f fun x hs h => ?_, pairCochains_ext fun u x h => ?_⟩
  · rw [hf x hs]
    exact c.2.2 _ x h
  · have hs := h.small
    have h' : Related r (Fin.cons hs.choose u : Fin 2 → U) x := h.cons_left hs.choose_spec
    have h₀ := congrFun (congrFun (congrArg Subtype.val hc) (Fin.cons hs.choose u)) x
    rw [pairLeft_apply _ h', AlexanderSpanier.coboundary_cons] at h₀
    rw [pairOfSmall_apply _ h, cutSmall_apply _ hs, hf x hs]
    refine Eq.trans ?_ (sub_eq_zero.1 h₀).symm
    refine Eq.trans ?_ (AlexanderSpanier.coboundary_zero_apply _ u).symm
    exact congrArg (c.1 · x) (funext fun i => by
      obtain rfl := (Fin.subsingleton_one : Subsingleton (Fin 1)).elim i 0
      rfl)

open Classical in
variable (r A) in
/-- **A point related to all entries of `u`**, chosen in `A` if there is such a point in `A`. -/
def insertPoint {p : ℕ} (u : Fin (p + 1) → U) (h : ∃ y, ∀ i, r (u i) y) : X :=
  if h' : ∃ y ∈ A, ∀ i, r (u i) y then h'.choose else h.choose

theorem insertPoint_spec {p : ℕ} (u : Fin (p + 1) → U) (h : ∃ y, ∀ i, r (u i) y) (i) :
    r (u i) (insertPoint r A u h) := by
  rw [insertPoint]
  split_ifs with h'
  exacts [h'.choose_spec.2 i, h.choose_spec i]

theorem insertPoint_mem {p : ℕ} (u : Fin (p + 1) → U) (h : ∃ y, ∀ i, r (u i) y)
    (h' : ∃ y ∈ A, ∀ i, r (u i) y) : insertPoint r A u h ∈ A := by
  rw [insertPoint, dite_eq_left h']
  exact h'.choose_spec.1

theorem Related.exists_point {p q : ℕ} {u : Fin p → U} {x : Fin (q + 1) → X}
    (h : Related r u x) : ∃ y, ∀ i, r (u i) y :=
  ⟨x 0, fun i => h i 0⟩

/-- **The rows are exact in positive degrees**: insert a point related to `u`. -/
theorem exists_pairRight_eq {p q : ℕ} (c : pairCochains r A R M p (q + 1))
    (hc : pairRight r A R M p (q + 1) c = 0) : ∃ w, pairRight r A R M p q w = c := by
  classical
  let f : (Fin (p + 1) → U) → (Fin (q + 1) → X) → M := fun u x =>
    if h : ∃ y, ∀ i, r (u i) y then c.1 u (Fin.cons (insertPoint r A u h) x) else 0
  have hf : ∀ u x, (h : ∃ y, ∀ i, r (u i) y) →
      f u x = c.1 u (Fin.cons (insertPoint r A u h) x) := fun _ _ h => dite_eq_left h
  refine ⟨cutPair f fun u x hr h => ?_, pairCochains_ext fun u x h => ?_⟩
  · rw [hf u x hr.exists_point]
    exact c.2.2 u _ fun j => Fin.cases
      (insertPoint_mem u _ ⟨x 0, h 0, fun i => hr i 0⟩) (fun j => h j) j
  · have hs := h.exists_point
    have h' : Related r u (Fin.cons (insertPoint r A u hs) x : Fin (q + 3) → X) :=
      h.cons_right (insertPoint_spec u hs)
    have h₀ := congrFun (congrFun (congrArg Subtype.val hc) u) (Fin.cons (insertPoint r A u hs) x)
    rw [pairRight_apply _ h', AlexanderSpanier.coboundary_cons] at h₀
    rw [pairRight_apply _ h]
    refine Eq.trans ?_ (sub_eq_zero.1 h₀).symm
    exact AlexanderSpanier.coboundary_congr fun i =>
      (cutPair_apply _ (h.comp_right _)).trans (hf u _ hs)

end Cochains

section Nerve

variable {U X : Type u} {r : U → X → Prop} {A : Set X} {G : Type} [Group G] [Subsingleton G]
  [MulAction G U] {K L : PreAbstractSimplicialComplex U} {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R}

variable (r A K L) in
/-- **The complexes of a relation**: the tuples that span faces of `K` are the tuples related to
some point, those of `L` are the tuples related to some point of `A`. -/
structure IsDowkerPair : Prop where
  /-- The tuples of `K`. -/
  spans_iff : ∀ {p : ℕ} {u : Fin (p + 1) → U}, Spans K u ↔ ∃ y, ∀ i, r (u i) y
  /-- The tuples of `L`. -/
  spans_iff_rel : ∀ {p : ℕ} {u : Fin (p + 1) → U}, Spans L u ↔ ∃ y ∈ A, ∀ i, r (u i) y

variable (h : IsDowkerPair r A K L)

theorem IsDowkerPair.spans (h : IsDowkerPair r A K L) {p q : ℕ} {u : Fin (p + 1) → U}
    {x : Fin (q + 1) → X} (hr : Related r u x) : Spans K u :=
  h.spans_iff.2 hr.exists_point

omit [Subsingleton G] in
/-- The coboundary of a tuple cochain as the coboundary of its extension by zero. -/
theorem value_coboundary {p : ℕ} (z : cochains K L (trivialCoeff G M) p) {u : Fin (p + 2) → U}
    (hu : Spans K u) : value (CechBorel.coboundary K L (trivialCoeff G M) p z) u =
      AlexanderSpanier.coboundary (value z) u := by
  rw [value_of_spans _ hu, coboundary_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [value_of_spans z (hu.comp _), ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rfl

omit [Subsingleton G] in
theorem cochains_ext {p : ℕ} {z z' : cochains K L (trivialCoeff G M) p}
    (h : ∀ u, Spans K u → value z u = value z' u) : z = z' :=
  Subtype.ext <| funext fun w => by
    have := h w.1 w.2
    rwa [value_of_spans z w.2, value_of_spans z' w.2] at this

variable (R M G) in
/-- The augmentation `(η z)(u; x₀) = z u`. -/
def pairOfTuple (p : ℕ) :
    cochains K L (trivialCoeff G M) p →ₗ[R] pairCochains r A R M p 0 where
  toFun z := cutPair (fun u _ => value z u) fun u x hr hx =>
    value_eq_zero z (h.spans_iff_rel.2 ⟨x 0, hx 0, fun i => hr i 0⟩)
  map_add' z z' := cutPair_add _ _ _ fun u x hr => by
    rw [value_of_spans _ (h.spans hr), value_of_spans _ (h.spans hr), value_of_spans _ (h.spans hr)]
    rfl
  map_smul' s z := cutPair_smul _ _ fun u x hr => by
    rw [value_of_spans _ (h.spans hr), value_of_spans _ (h.spans hr)]
    rfl

omit [Subsingleton G] in
theorem pairOfTuple_apply {p : ℕ} (z : cochains K L (trivialCoeff G M) p) {u : Fin (p + 1) → U}
    {x : Fin 1 → X} (hr : Related r u x) : (pairOfTuple G R M h p z).1 u x = value z u :=
  ite_eq_left hr

omit [Subsingleton G] in
theorem pairLeft_pairOfTuple {p : ℕ} (z : cochains K L (trivialCoeff G M) p) :
    pairLeft r A R M p 0 (pairOfTuple G R M h p z) =
      pairOfTuple G R M h (p + 1) (CechBorel.coboundary K L (trivialCoeff G M) p z) :=
  pairCochains_ext fun u x hr => by
    rw [pairLeft_apply _ hr, pairOfTuple_apply h _ hr, value_coboundary z (h.spans hr)]
    exact AlexanderSpanier.coboundary_congr fun i => pairOfTuple_apply h z (hr.comp_left _)

omit [Subsingleton G] in
theorem pairRight_pairOfTuple {p : ℕ} (z : cochains K L (trivialCoeff G M) p) :
    pairRight r A R M p 0 (pairOfTuple G R M h p z) = 0 :=
  pairCochains_ext fun u x hr => by
    rw [pairRight_apply _ hr, AlexanderSpanier.coboundary_congr (ψ := fun _ => value z u) fun i =>
      pairOfTuple_apply h z (hr.comp_right _)]
    simp [AlexanderSpanier.coboundary, Fin.sum_univ_succ]

omit [Subsingleton G] in
theorem pairOfTuple_injective (p : ℕ) : Function.Injective (pairOfTuple G R M h p) :=
  fun z z' e => cochains_ext fun u hu => by
    obtain ⟨y, hy⟩ := h.spans_iff.1 hu
    have hr : Related r u (fun _ : Fin 1 => y) := fun i _ => hy i
    rw [← pairOfTuple_apply h z hr, ← pairOfTuple_apply h z' hr, e]

/-- **The rows are exact at the augmentation.** -/
theorem exists_pairOfTuple_eq {p : ℕ} (c : pairCochains r A R M p 0)
    (hc : pairRight r A R M p 0 c = 0) : ∃ z, pairOfTuple G R M h p z = c := by
  let z : cochains K L (trivialCoeff G M) p :=
    ⟨fun u => c.1 u.1 fun _ => insertPoint r A u.1 (h.spans_iff.1 u.2), fun g x y e => by
      obtain rfl : y = x := Subtype.ext (e.trans (funext fun i => by
        rw [Subsingleton.elim g 1, one_smul]))
      rfl, fun u hu => c.2.2 _ _ fun _ => insertPoint_mem _ _ (h.spans_iff_rel.1 hu)⟩
  refine ⟨z, pairCochains_ext fun u x hr => ?_⟩
  have hu := h.spans hr
  have h' : Related r u (Fin.cons (insertPoint r A u (h.spans_iff.1 hu)) x : Fin 2 → X) :=
    hr.cons_right (insertPoint_spec u _)
  have h₀ := congrFun (congrFun (congrArg Subtype.val hc) u)
    (Fin.cons (insertPoint r A u (h.spans_iff.1 hu)) x)
  rw [pairRight_apply _ h', AlexanderSpanier.coboundary_cons] at h₀
  rw [pairOfTuple_apply h _ hr, value_of_spans _ hu]
  refine Eq.trans ?_ (sub_eq_zero.1 h₀).symm
  refine Eq.trans ?_ (AlexanderSpanier.coboundary_zero_apply _ x).symm
  exact congrArg (c.1 u) (funext fun i => by
    obtain rfl := (Fin.subsingleton_one : Subsingleton (Fin 1)).elim i 0
    rfl)

variable (R M G) in
/-- **The augmented double complex of a relation**: functions of related pairs, augmented by the
functions of small tuples of points and by the cochains of the pair `(K, L)`. -/
def double : AugmentedDouble R (fun q => smallCochains r A R M q)
    (fun p => cochains K L (trivialCoeff G M) p) (fun p q => pairCochains r A R M p q) where
  δA := smallCoboundary r A R M
  δB := CechBorel.coboundary K L (trivialCoeff G M)
  d := pairLeft r A R M
  D := pairRight r A R M
  ε := pairOfSmall r A R M
  η := pairOfTuple G R M h
  d_d _ _ := pairLeft_pairLeft
  D_D _ _ := pairRight_pairRight
  d_D _ _ := pairLeft_pairRight
  D_ε _ := pairRight_pairOfSmall
  d_η _ := pairLeft_pairOfTuple h
  d_ε _ := pairLeft_pairOfSmall
  D_η _ := pairRight_pairOfTuple h
  ε_injective := pairOfSmall_injective
  η_injective := pairOfTuple_injective h
  exists_ε _ := exists_pairOfSmall_eq
  exists_η _ := exists_pairOfTuple_eq h
  exists_d _ _ := exists_pairLeft_eq
  exists_D _ _ := exists_pairRight_eq

end Nerve

end TopComb.Cech.Dowker
