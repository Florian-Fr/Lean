import TopComb.Shelling.RestrictionFaces
import TopComb.Shelling.PrefixReplacement
import TopComb.Shelling.Reversal
import TopComb.LocalHomology.BallRidges

/-! # Statements and axioms: restriction faces and modifications of shellings

The statements of the restriction face criterion, of the replacement of an initial segment of a
shelling, of the reversal of the shellings of spheres, and of the results on ridges and links of
triangulated balls, the definitions in them, and the axioms of each. From the formalization of
arXiv:2607.20717. -/

/--
info: def PreAbstractSimplicialComplex.IsShellingOrder.{u_1} : {ι : Type u_1} → ℕ → {m : ℕ} →
    (Fin m → Finset ι) → Prop :=
fun {ι : Type u_1} (d : ℕ) {m : ℕ} (F : Fin m → Finset ι) =>
  (∀ (j : Fin m), (F j).card = d + 1) ∧
    ∀ ⦃i j : Fin m⦄,
      i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧ ↑(F i) ∩ ↑(F j) ⊆ ↑(F k) ∩ ↑(F j) ∧ ↑(F k) ∩ ↑(F
    j) = ↑(F j) \ {x}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsShellingOrder

/--
info: 'PreAbstractSimplicialComplex.IsShellingOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsShellingOrder

/--
info: def PreAbstractSimplicialComplex.restrictionSet.{u_1} : {ι : Type u_1} →
  {m : ℕ} → (Fin m → Finset ι) → Fin m → Finset ι :=
fun {ι : Type u_1} {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) => {x ∈ F j | ∃ i < j, ↑(F j) \ {x}
    ⊆ ↑(F i)}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.restrictionSet

/--
info: 'PreAbstractSimplicialComplex.restrictionSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.restrictionSet

/--
info: def PreAbstractSimplicialComplex.ofFacets.{u_1} : {ι : Type u_1} →
  {m : ℕ} → (Fin m → Finset ι) → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} {m : ℕ} (F : Fin m → Finset ι) =>
  { faces := {σ : Finset ι | σ.Nonempty ∧ ∃ (j : Fin m), σ ⊆ F j}, isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.ofFacets

/--
info: 'PreAbstractSimplicialComplex.ofFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.ofFacets

/--
info: def PreAbstractSimplicialComplex.ofFacetFinset.{u_1} : {ι : Type u_1} →
  Finset (Finset ι) → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} (F : Finset (Finset ι)) =>
  { faces := {ρ : Finset ι | ρ.Nonempty ∧ ∃ φ ∈ F, ρ ⊆ φ}, isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.ofFacetFinset

/--
info: 'PreAbstractSimplicialComplex.ofFacetFinset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.ofFacetFinset

/--
info: structure TopComb.Shelling.IsRestrictionFace.{u_1} {ι : Type u_1} [DecidableEq ι] {m : ℕ}
    (F : Fin m → Finset ι)
  (j : Fin m) (X : Finset ι) : Prop
number of parameters: 6
fields:
  TopComb.Shelling.IsRestrictionFace.subset : X ⊆ F j
  TopComb.Shelling.IsRestrictionFace.exists_lt : ∀ x ∈ X, ∃ i < j, (F j).erase x ⊆ F i
  TopComb.Shelling.IsRestrictionFace.not_subset : ∀ i < j, ¬X ⊆ F i
constructor:
  TopComb.Shelling.IsRestrictionFace.mk.{u_1} {ι : Type u_1} [DecidableEq ι] {m : ℕ} {F : Fin m →
    Finset ι} {j : Fin m}
    {X : Finset ι} (subset : X ⊆ F j) (exists_lt : ∀ x ∈ X, ∃ i < j, (F j).erase x ⊆ F i)
    (not_subset : ∀ i < j, ¬X ⊆ F i) : TopComb.Shelling.IsRestrictionFace F j X
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Shelling.IsRestrictionFace

/--
info: 'TopComb.Shelling.IsRestrictionFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.IsRestrictionFace

/--
info: TopComb.Shelling.IsRestrictionFace.eq_restrictionSet.{u_1} {ι : Type u_1} [DecidableEq ι]
    {m : ℕ} {F : Fin m → Finset ι}
  {j : Fin m} {X : Finset ι} (h : TopComb.Shelling.IsRestrictionFace F j X) :
  X = PreAbstractSimplicialComplex.restrictionSet F j
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.IsRestrictionFace.eq_restrictionSet

/--
info: 'TopComb.Shelling.IsRestrictionFace.eq_restrictionSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.IsRestrictionFace.eq_restrictionSet

/--
info: TopComb.Shelling.isShellingOrder_iff_forall_exists_isRestrictionFace.{u_1} {ι : Type u_1}
    [DecidableEq ι] {d m : ℕ}
  {F : Fin m → Finset ι} (hcard : ∀ (j : Fin m), (F j).card = d + 1) :
  PreAbstractSimplicialComplex.IsShellingOrder d F ↔
    ∀ (j : Fin m), ∃ (X : Finset ι), TopComb.Shelling.IsRestrictionFace F j X
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.isShellingOrder_iff_forall_exists_isRestrictionFace

/--
info: 'TopComb.Shelling.isShellingOrder_iff_forall_exists_isRestrictionFace' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.isShellingOrder_iff_forall_exists_isRestrictionFace

/--
info: TopComb.Shelling.isShellingOrder_of_relation.{u_1, u_2} {ι : Type u_1} [DecidableEq ι] {d m
    : ℕ} {α : Type u_2}
  {S : Set α} {f X : α → Finset ι} {r : α → α → Prop} (hcard : ∀ a ∈ S, (f a).card = d + 1) (hX :
    ∀ a ∈ S, X a ⊆ f a)
  (h1 : ∀ a ∈ S, ∀ x ∈ X a, ∃ b ∈ S, r b a ∧ (f a).erase x ⊆ f b) (h2 : ∀ a ∈ S, ∀ b ∈ S, r b a →
    ¬X a ⊆ f b)
  (hr : ∀ a ∈ S, ∀ b ∈ S, r a b → ¬r b a) {e : Fin m → α} (he : Set.range e = S)
  (hlt : ∀ (i j : Fin m), i < j → r (e i) (e j)) :
  (PreAbstractSimplicialComplex.IsShellingOrder d fun (j : Fin m) => f (e j)) ∧
    ∀ (j : Fin m), PreAbstractSimplicialComplex.restrictionSet (fun (j : Fin m) => f (e j)) j = X
    (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.isShellingOrder_of_relation

/--
info: 'TopComb.Shelling.isShellingOrder_of_relation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.isShellingOrder_of_relation

/--
info: TopComb.Shelling.exists_enumeration.{u_2} {α : Type u_2} (S : Finset α) (r : α → α → Prop)
  (hr : IsStrictTotalOrder ↥S fun (a b : ↥S) => r ↑a ↑b) :
  ∃ (e : Fin S.card → α), Set.range e = ↑S ∧ ∀ (i j : Fin S.card), i < j → r (e i) (e j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.exists_enumeration

/--
info: 'TopComb.Shelling.exists_enumeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.exists_enumeration

/--
info: TopComb.Shelling.ofFacetFinset_eq_ofFacets.{u_1} {ι : Type u_1} {m : ℕ} {𝓕 : Finset (Finset
    ι)} {F : Fin m → Finset ι}
  (h : Set.range F = ↑𝓕) : PreAbstractSimplicialComplex.ofFacetFinset 𝓕 =
    PreAbstractSimplicialComplex.ofFacets F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.ofFacetFinset_eq_ofFacets

/--
info: 'TopComb.Shelling.ofFacetFinset_eq_ofFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.ofFacetFinset_eq_ofFacets

/--
info: def PreAbstractSimplicialComplex.IsPure.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (n : ℕ) =>
  ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = n + 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsPure

/--
info: 'PreAbstractSimplicialComplex.IsPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsPure

/--
info: def PreAbstractSimplicialComplex.IsRidge.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) => ρ ∈ K ∧ ρ.card
    = d
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsRidge

/--
info: 'PreAbstractSimplicialComplex.IsRidge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsRidge

/--
info: def PreAbstractSimplicialComplex.incidentFacets.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Set (Finset ι) :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) =>
  {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ ∧ σ.card = d + 1}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.incidentFacets

/--
info: 'PreAbstractSimplicialComplex.incidentFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.incidentFacets

/--
info: def PreAbstractSimplicialComplex.IsWeakPseudomanifold.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, K.IsRidge d ρ → (K.incidentFacets d ρ).encard ≤ 2
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsWeakPseudomanifold

/--
info: 'PreAbstractSimplicialComplex.IsWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsWeakPseudomanifold

/--
info: def PreAbstractSimplicialComplex.IsBoundaryRidge.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Finset ι → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (ρ : Finset ι) =>
  K.IsRidge d ρ ∧ (K.incidentFacets d ρ).encard = 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsBoundaryRidge

/--
info: 'PreAbstractSimplicialComplex.IsBoundaryRidge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsBoundaryRidge

/--
info: def PreAbstractSimplicialComplex.pseudomanifoldBoundary.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  { faces := {τ : Finset ι | τ.Nonempty ∧ ∃ (ρ : Finset ι), K.IsBoundaryRidge d ρ ∧ τ ⊆ ρ},
    isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.pseudomanifoldBoundary

/--
info: 'PreAbstractSimplicialComplex.pseudomanifoldBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.pseudomanifoldBoundary

/--
info: def TopComb.ComplexClasses.HasConnectedLinks.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → PreAbstractSimplicialComplex ι → Prop :=
fun {ι : Type u_1} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) =>
  ∀ σ ∈ TopComb.augFaces K, ∀ τ ∈ K.link σ, 2 ≤ τ.card → ConnectedSpace (TopComb.Nerve.Poly
    (K.link σ))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.ComplexClasses.HasConnectedLinks

/--
info: 'TopComb.ComplexClasses.HasConnectedLinks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.HasConnectedLinks

/--
info: TopComb.Shelling.mem_pseudomanifoldBoundary_of_subset.{u_1} {ι : Type u_1} [DecidableEq ι]
    {d : ℕ}
  {K L : PreAbstractSimplicialComplex ι} (hK : K.IsWeakPseudomanifold d)
  (hlink : TopComb.ComplexClasses.HasConnectedLinks K) (hL : L.IsPure d) (hLK : L ≤ K) {σ A :
    Finset ι} (hσ : σ ∈ L)
  (hA : A ∈ K) (hAd : A.card = d + 1) (hAL : A ∉ L) (hσA : σ ⊆ A) : σ ∈ L.pseudomanifoldBoundary d
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.mem_pseudomanifoldBoundary_of_subset

/--
info: 'TopComb.Shelling.mem_pseudomanifoldBoundary_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.mem_pseudomanifoldBoundary_of_subset

/--
info: TopComb.Shelling.isShellingOrder_zero_iff.{u_1} {ι : Type u_1} [DecidableEq ι] {m : ℕ} {F :
    Fin m → Finset ι} :
  PreAbstractSimplicialComplex.IsShellingOrder 0 F ↔ (∀ (i : Fin m), (F i).card = 1) ∧
    Function.Injective F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.isShellingOrder_zero_iff

/--
info: 'TopComb.Shelling.isShellingOrder_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.isShellingOrder_zero_iff

/--
info: TopComb.Shelling.IsShellingOrder.replace_prefix.{u_1} {ι : Type u_1} [DecidableEq ι] {d m n
    r : ℕ}
  {F : Fin (m + n) → Finset ι} {G : Fin r → Finset ι} (hF :
    PreAbstractSimplicialComplex.IsShellingOrder d F)
  (hG : PreAbstractSimplicialComplex.IsShellingOrder d G) (hm : 0 < m)
  (hK : (PreAbstractSimplicialComplex.ofFacets F).IsWeakPseudomanifold d)
  (hK1 : TopComb.ComplexClasses.HasConnectedLinks (PreAbstractSimplicialComplex.ofFacets F))
  (hK' : (PreAbstractSimplicialComplex.ofFacets (Fin.append G (F ∘ Fin.natAdd
    m))).IsWeakPseudomanifold d)
  (hK1' :
    TopComb.ComplexClasses.HasConnectedLinks (PreAbstractSimplicialComplex.ofFacets (Fin.append G
    (F ∘ Fin.natAdd m))))
  (hne : ∀ (i : Fin r) (j : Fin n), G i ≠ F (Fin.natAdd m j))
  (hbd :
    (PreAbstractSimplicialComplex.ofFacets G).pseudomanifoldBoundary d =
      (PreAbstractSimplicialComplex.ofFacets (F ∘ Fin.castAdd n)).pseudomanifoldBoundary d) :
  PreAbstractSimplicialComplex.IsShellingOrder d (Fin.append G (F ∘ Fin.natAdd m))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.IsShellingOrder.replace_prefix

/--
info: 'TopComb.Shelling.IsShellingOrder.replace_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.IsShellingOrder.replace_prefix

/--
info: structure TopComb.IsFacePartition.{u_1, u_2} {ι : Type u_1} {J : Type u_2} (K :
    PreAbstractSimplicialComplex ι) (d : ℕ)
  (F R : J → Finset ι) : Prop
number of parameters: 6
fields:
  TopComb.IsFacePartition.card_eq : ∀ (j : J), (F j).card = d
  TopComb.IsFacePartition.mem : ∀ (j : J), F j = ∅ ∨ F j ∈ K
  TopComb.IsFacePartition.subset : ∀ (j : J), R j ⊆ F j
  TopComb.IsFacePartition.existsUnique : ∀ (σ : Finset ι), σ = ∅ ∨ σ ∈ K → ∃! j : J, R j ⊆ σ ∧ σ
    ⊆ F j
constructor:
  TopComb.IsFacePartition.mk.{u_1, u_2} {ι : Type u_1} {J : Type u_2} {K :
    PreAbstractSimplicialComplex ι} {d : ℕ}
    {F R : J → Finset ι} (card_eq : ∀ (j : J), (F j).card = d) (mem : ∀ (j : J), F j = ∅ ∨ F j ∈
    K)
    (subset : ∀ (j : J), R j ⊆ F j) (existsUnique : ∀ (σ : Finset ι), σ = ∅ ∨ σ ∈ K → ∃! j : J, R
    j ⊆ σ ∧ σ ⊆ F j) :
    TopComb.IsFacePartition K d F R
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.IsFacePartition

/--
info: 'TopComb.IsFacePartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFacePartition

/--
info: def PreAbstractSimplicialComplex.link.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → PreAbstractSimplicialComplex ι → Finset ι → PreAbstractSimplicialComplex ι :=
fun {ι : Type u_1} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) =>
  { faces := {ρ : Finset ι | ρ.Nonempty ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K}, isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.link

/--
info: 'PreAbstractSimplicialComplex.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.link

/--
info: def PreAbstractSimplicialComplex.eulerChar.{u_1} : {ι : Type u_1} →
    PreAbstractSimplicialComplex ι → ℤ :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) => ∑ᶠ (σ : TauCeti.SetLike.Face K), (-1)
    ^ ((↑σ).card + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.eulerChar

/--
info: 'PreAbstractSimplicialComplex.eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.eulerChar

/--
info: def PreAbstractSimplicialComplex.IsEulerianSphere.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.faces.Finite ∧
    (∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ d) ∧
      1 - K.eulerChar = (-1) ^ d ∧ ∀ ⦃σ : Finset ι⦄, σ ∈ K → 1 - (K.link σ).eulerChar = (-1) ^ (d
    - σ.card)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsEulerianSphere

/--
info: 'PreAbstractSimplicialComplex.IsEulerianSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsEulerianSphere

/--
info: TopComb.IsFacePartition.complement.{u_1, u_2} {ι : Type u_1} [DecidableEq ι] {J : Type u_2}
  {K : PreAbstractSimplicialComplex ι} {D : ℕ} {F R : J → Finset ι} [Finite J] (h :
    TopComb.IsFacePartition K D F R)
  (hK : K.IsEulerianSphere D) : TopComb.IsFacePartition K D F fun (j : J) => F j \ R j
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.IsFacePartition.complement

/--
info: 'TopComb.IsFacePartition.complement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFacePartition.complement

/--
info: TopComb.Shelling.IsShellingOrder.comp_rev.{u_1} {ι : Type u_1} [DecidableEq ι] {d m : ℕ} {F
    : Fin m → Finset ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F)
  (hK : (PreAbstractSimplicialComplex.ofFacets F).IsEulerianSphere (d + 1)) :
  PreAbstractSimplicialComplex.IsShellingOrder d (F ∘ Fin.rev)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.IsShellingOrder.comp_rev

/--
info: 'TopComb.Shelling.IsShellingOrder.comp_rev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.IsShellingOrder.comp_rev

/--
info: TopComb.Shelling.IsShellingOrder.comp_strictMono.{u_1} {ι : Type u_1} [DecidableEq ι] {d m
    n : ℕ} {F : Fin m → Finset ι}
  (hF : PreAbstractSimplicialComplex.IsShellingOrder d F) {f : Fin n → Fin m} (hf : StrictMono f)
  (hr : ∀ (j : Fin n), ∀ k < f j, k ∈ Set.range f) : PreAbstractSimplicialComplex.IsShellingOrder
    d (F ∘ f)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.IsShellingOrder.comp_strictMono

/--
info: 'TopComb.Shelling.IsShellingOrder.comp_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.IsShellingOrder.comp_strictMono

/--
info: TopComb.Shelling.IsShellingOrder.comp_natAdd_rev.{u_1} {ι : Type u_1} [DecidableEq ι] {d m
    n : ℕ}
  {F : Fin (m + n) → Finset ι} (hF : PreAbstractSimplicialComplex.IsShellingOrder d F)
  (hK : (PreAbstractSimplicialComplex.ofFacets F).IsEulerianSphere (d + 1)) :
  PreAbstractSimplicialComplex.IsShellingOrder d (F ∘ Fin.natAdd m ∘ Fin.rev)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.IsShellingOrder.comp_natAdd_rev

/--
info: 'TopComb.Shelling.IsShellingOrder.comp_natAdd_rev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.IsShellingOrder.comp_natAdd_rev

/--
info: def PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold.{u_1} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} (K : PreAbstractSimplicialComplex ι) (d : ℕ) =>
  K.IsWeakPseudomanifold d ∧ K.pseudomanifoldBoundary d = ⊥
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold

/--
info: 'PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold

/--
info: TopComb.Shelling.pseudomanifoldBoundary_eq_of_isClosedWeakPseudomanifold.{u_1} {ι : Type
    u_1} {d m n : ℕ}
  {F : Fin (m + n) → Finset ι} (hF : ∀ (j : Fin (m + n)), (F j).card = d + 1) (hinj :
    Function.Injective F)
  (hK : (PreAbstractSimplicialComplex.ofFacets F).IsClosedWeakPseudomanifold d) :
  (PreAbstractSimplicialComplex.ofFacets (F ∘ Fin.natAdd m)).pseudomanifoldBoundary d =
    (PreAbstractSimplicialComplex.ofFacets (F ∘ Fin.castAdd n)).pseudomanifoldBoundary d
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Shelling.pseudomanifoldBoundary_eq_of_isClosedWeakPseudomanifold

/--
info: 'TopComb.Shelling.pseudomanifoldBoundary_eq_of_isClosedWeakPseudomanifold' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Shelling.pseudomanifoldBoundary_eq_of_isClosedWeakPseudomanifold

/--
info: def TopComb.poly.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) → PreAbstractSimplicialComplex ι → Set K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) =>
  {y : K.Realization | (↑y).support ∈ P}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.poly

/--
info: 'TopComb.poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poly

/--
info: @[reducible] def TopComb.Nerve.Poly.{u_1} : {ι : Type u_1} → PreAbstractSimplicialComplex ι
    → Type u_1 :=
fun {ι : Type u_1} (P : PreAbstractSimplicialComplex ι) => ↑(TopComb.poly ⊤ P)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Nerve.Poly

/--
info: 'TopComb.Nerve.Poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Poly

/--
info: TopComb.LocalHomology.hasConnectedLinks_of_homeomorph_closedBall.{u_1} {d : ℕ} {ι : Type
    u_1}
  {K : PreAbstractSimplicialComplex ι} [DecidableEq ι] (hK : K.faces.Finite)
  (e : TopComb.Nerve.Poly K ≃ₜ ↑(Metric.closedBall 0 1)) :
    TopComb.ComplexClasses.HasConnectedLinks K
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.LocalHomology.hasConnectedLinks_of_homeomorph_closedBall

/--
info: 'TopComb.LocalHomology.hasConnectedLinks_of_homeomorph_closedBall' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.hasConnectedLinks_of_homeomorph_closedBall

/--
info: TopComb.LocalHomology.isWeakPseudomanifold_of_homeomorph_closedBall.{u_1} {d : ℕ} {ι : Type
    u_1}
  {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (e : TopComb.Nerve.Poly K ≃ₜ
    ↑(Metric.closedBall 0 1)) :
  K.IsWeakPseudomanifold d
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.LocalHomology.isWeakPseudomanifold_of_homeomorph_closedBall

/--
info: 'TopComb.LocalHomology.isWeakPseudomanifold_of_homeomorph_closedBall' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isWeakPseudomanifold_of_homeomorph_closedBall

/--
info: def PreAbstractSimplicialComplex.IsCombinatorialBall.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → PreAbstractSimplicialComplex ι → ℕ → Prop :=
fun {ι : Type u_1} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (n : ℕ) =>
  ∃ (V : Finset ι), V.card = n + 1 ∧ K.StellarEquivalentUpToRelabeling
    (PreAbstractSimplicialComplex.simplex V)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print PreAbstractSimplicialComplex.IsCombinatorialBall

/--
info: 'PreAbstractSimplicialComplex.IsCombinatorialBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PreAbstractSimplicialComplex.IsCombinatorialBall

/--
info: TopComb.LocalHomology.nonempty_homeomorph_closedBall_of_isCombinatorialBall.{u_1} {d : ℕ}
    {ι : Type u_1}
  {K : PreAbstractSimplicialComplex ι} [DecidableEq ι] (h : K.IsCombinatorialBall d) :
  Nonempty (TopComb.Nerve.Poly K ≃ₜ ↑(Metric.closedBall 0 1))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.LocalHomology.nonempty_homeomorph_closedBall_of_isCombinatorialBall

/--
info: 'TopComb.LocalHomology.nonempty_homeomorph_closedBall_of_isCombinatorialBall' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.nonempty_homeomorph_closedBall_of_isCombinatorialBall
