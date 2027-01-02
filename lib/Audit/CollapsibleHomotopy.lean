module

import TopComb.Leray.CollapsibleHomotopy
import TopComb.Leray.TopHomology
import TopComb.Leray.SimplicialRetract

/-! Guards the homotopy type and the integral homology of collapsible complexes. -/

open TopComb TopComb.Leray Finset

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsElementaryCollapse.{u_1} : {α : Type u_1} → ℕ → Set (Finset α) → Set
    (Finset α) → Prop :=
fun {α : Type u_1} (d : ℕ) (S S' : Set (Finset α)) =>
  ∃ (σ : Finset α) (τ : Finset α),
    σ ⊆ τ ∧ τ ∈ S ∧ #σ ≤ d ∧ (∀ ρ ∈ S, σ ⊆ ρ → ρ ⊆ τ) ∧ S' = {ρ : Finset α | ρ ∈ S ∧ ¬σ ⊆ ρ}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsElementaryCollapse

/--
info: 'TopComb.Leray.IsElementaryCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsElementaryCollapse

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsCollapsible.{u_1} : {α : Type u_1} → ℕ → Set (Finset α) → Prop :=
fun {α : Type u_1} (d : ℕ) (S : Set (Finset α)) => Relation.ReflTransGen (IsElementaryCollapse d)
    S ∅
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsCollapsible

/--
info: 'TopComb.Leray.IsCollapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.augFaces.{u_1} : {α : Type u_1} → PreAbstractSimplicialComplex α → Set
    (Finset α) :=
fun {α : Type u_1} (K : PreAbstractSimplicialComplex α) => {s : Finset α | s = ∅ ∨ s ∈ K}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.augFaces

/--
info: 'TopComb.SetChain.augFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.augFaces

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.Nerve.Poly.{u_1} : {ι : Type u_1} → PreAbstractSimplicialComplex ι
    → Type u_1 :=
fun {ι : Type u_1} (P : PreAbstractSimplicialComplex ι) => ↑(poly ⊤ P)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Nerve.Poly

/--
info: 'TopComb.Nerve.Poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Poly

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.IsCollapsible.exists_isAcyclic.{u} {α : Type u} {d : ℕ} (hd : 1 ≤ d) {S : Set
    (Finset α)}
  (hS : IsLowerSet S) (h : IsCollapsible d S) :
  ∃ (N : PosetMatching (Finset α)),
    N.IsAcyclic ∧ (∀ σ ∉ N.critical, σ ∈ S ∧ σ.Nonempty) ∧ ∀ σ ∈ S, σ ∈ N.critical → #σ ≤ d
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsCollapsible.exists_isAcyclic

/--
info: 'TopComb.Leray.IsCollapsible.exists_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_isAcyclic

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.IsCollapsible.exists_cwComplex_homotopyEquiv.{u} {α : Type u} {d : ℕ} (hd : 1
    ≤ d)
  {K : PreAbstractSimplicialComplex α} (h : IsCollapsible d (SetChain.augFaces K)) :
  ∃ (W : Type u) (x : TopologicalSpace W) (_ : T2Space W) (x_2 : Topology.CWComplex Set.univ),
    Topology.RelCWComplex.Finite Set.univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Nerve.Poly K) W) ∧
        ∀ (m : ℕ), d ≤ m → IsEmpty (Topology.RelCWComplex.cell Set.univ m)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsCollapsible.exists_cwComplex_homotopyEquiv

/--
info: 'TopComb.Leray.IsCollapsible.exists_cwComplex_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_cwComplex_homotopyEquiv

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.HZero.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → ℕ → Prop :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (k : ℕ) =>
  ∀ (z : Finset α →₀ R),
    SetChain.supp R S (k + 1) z →
      (SetChain.bd R) z = 0 → ∃ (y : Finset α →₀ R), SetChain.supp R S (k + 2) y ∧ (SetChain.bd
    R) y = z
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.HZero

/--
info: 'TopComb.SetChain.HZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.HZero

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.cycles.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → Set (Finset α) → ℕ → Submodule R
    (Finset α →₀ R) :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (d : ℕ) =>
  Finsupp.supported R R (SetChain.faces S (d + 1)) ⊓ (SetChain.bd R).ker
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.cycles

/--
info: 'TopComb.SetChain.cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.cycles

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.boundaries.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → Set (Finset α) → ℕ → Submodule R
    (Finset α →₀ R) :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (d : ℕ) =>
  Submodule.map (SetChain.bd R) (Finsupp.supported R R (SetChain.faces S (d + 2)))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.boundaries

/--
info: 'TopComb.SetChain.boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.boundaries

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.SetChain.RedHom.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → ℕ → Type (max u_1 u_2) :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (d : ℕ) =>
  ↥(Submodule.map (SetChain.boundaries R S d).mkQ (SetChain.cycles R S d))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.RedHom

/--
info: 'TopComb.SetChain.RedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.inclusionRedHom.{u_1} : {α : Type u_1} →
  [inst : LinearOrder α] →
    {A B : Set (Finset α)} → A ⊆ B → (d : ℕ) → SetChain.RedHom ℤ A d →ₗ[ℤ] SetChain.RedHom ℤ B d
    :=
fun {α : Type u_1} [LinearOrder α] {A B : Set (Finset α)} (hAB : A ⊆ B) (d : ℕ) =>
    SetChain.RedHom.map ⋯ ⋯ d
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.inclusionRedHom

/--
info: 'TopComb.Leray.inclusionRedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.inclusionRedHom

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.inclusionRedHom_homClass.{u_1} {α : Type u_1} [LinearOrder α] {A B : Set
    (Finset α)} (hAB : A ⊆ B) {d : ℕ}
  (z : ↥(SetChain.cycles ℤ A d)) :
  (inclusionRedHom hAB d) ((SetChain.homClass ℤ A d) z) = (SetChain.homClass ℤ B d) ⟨↑z, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.inclusionRedHom_homClass

/--
info: 'TopComb.Leray.inclusionRedHom_homClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.inclusionRedHom_homClass

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.mem_boundaries_of_smul_mem.{u_1} {α : Type u_1} [LinearOrder α] {S : Set
    (Finset α)} (hS : IsLowerSet S)
  {d N : ℕ} (hN : N ≠ 0) (h : SetChain.HZero (ZMod N) S (d + 1)) {x : Finset α →₀ ℤ}
  (hx : ↑N • x ∈ SetChain.boundaries ℤ S d) : x ∈ SetChain.boundaries ℤ S d
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.mem_boundaries_of_smul_mem

/--
info: 'TopComb.Leray.mem_boundaries_of_smul_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.mem_boundaries_of_smul_mem

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.IsCollapsible.free_redHom.{u_1} {α : Type u_1} [LinearOrder α] {S : Set
    (Finset α)} (hS : IsLowerSet S)
  {d : ℕ} (h : IsCollapsible (d + 1) S) :
  (∀ (i : ℕ), d < i → SetChain.HZero ℤ S i) ∧
    Module.Finite ℤ (SetChain.RedHom ℤ S d) ∧ Module.Free ℤ (SetChain.RedHom ℤ S d)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsCollapsible.free_redHom

/--
info: 'TopComb.Leray.IsCollapsible.free_redHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.free_redHom

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.exists_leftInverse_redHom_induced.{u_1} {α : Type u_1} [LinearOrder α] {S :
    Set (Finset α)}
  (hS : IsLowerSet S) {m : ℕ} (h : ∀ (v : α), {v} ∈ S → IsCollapsible (m + 1) (link S {v})) {W W'
    : Finset α}
  (hW : induced S W ⊆ induced S W') (hW' : W ⊆ W') :
  (∃ (p : SetChain.RedHom ℤ (induced S W') (m + 1) →ₗ[ℤ] SetChain.RedHom ℤ (induced S W) (m + 1)),
      p ∘ₗ inclusionRedHom hW (m + 1) = LinearMap.id) ∧
    Module.Finite ℤ (SetChain.RedHom ℤ (induced S W') (m + 1) ⧸ (inclusionRedHom hW (m +
    1)).range) ∧
      Module.Free ℤ (SetChain.RedHom ℤ (induced S W') (m + 1) ⧸ (inclusionRedHom hW (m +
    1)).range)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.exists_leftInverse_redHom_induced

/--
info: 'TopComb.Leray.exists_leftInverse_redHom_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_leftInverse_redHom_induced

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.exists_leftInverse_redHom_of_retraction.{u_1} {α : Type u_1} [LinearOrder α]
    {S T : Set (Finset α)}
  (hTS : T ⊆ S) {f : α → α} (hf : ∀ s ∈ S, image f s ∈ T) (hfix : ∀ s ∈ T, ∀ x ∈ s, f x = x) (d :
    ℕ) :
  ∃ (p : SetChain.RedHom ℤ S d →ₗ[ℤ] SetChain.RedHom ℤ T d), p ∘ₗ inclusionRedHom hTS d =
    LinearMap.id
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.exists_leftInverse_redHom_of_retraction

/--
info: 'TopComb.Leray.exists_leftInverse_redHom_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_leftInverse_redHom_of_retraction

set_option pp.funBinderTypes true in
/--
info: TopComb.Leray.exists_int_summand_of_crossPolytope.{u_1} {α : Type u_1} [LinearOrder α] {T :
    Set (Finset α)}
  {a b : ℕ → α} {d : ℕ} (h : PairsDisjoint a b (d + 1))
  (hmem : ∀ (s : Finset α), IsPartialTransversal a b (d + 1) s → s ∈ T) (hcard : ∀ s ∈ T, #s ≤ d
    + 1) :
  ∃ (i : ℤ →ₗ[ℤ] SetChain.RedHom ℤ T d) (p : SetChain.RedHom ℤ T d →ₗ[ℤ] ℤ), p ∘ₗ i = LinearMap.id
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.exists_int_summand_of_crossPolytope

/--
info: 'TopComb.Leray.exists_int_summand_of_crossPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_int_summand_of_crossPolytope
