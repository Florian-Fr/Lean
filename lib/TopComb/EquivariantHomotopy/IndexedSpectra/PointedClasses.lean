module

public import TopComb.EquivariantHomotopy.StableTheories.GradedRepresentations
public import TopComb.EquivariantHomotopy.StableTheory.OrbitCollapse

/-!
# Pointed homotopy classes and smash products

For pointed `G`-spaces `A` and `B`, in possibly different universes, let `[A, B]` be the set of
pointed `G`-homotopy classes (`TopComb.PointedGSpace.HoMap`). This file contains the composition of
classes, the smash product of pointed `G`-spaces (`TopComb.PointedGSpace.smash`) and the maps

* `S ∧ (A ∧ B) → (S ∧ A) ∧ B` (`TopComb.PointedGSpace.assocLeft`),
* `S ∧ (A ∧ B) → A ∧ (S ∧ B)` (`TopComb.PointedGSpace.exchange`),

which are continuous for locally compact `S` and arbitrary spaces `A` and `B`.

The second map need not have a continuous inverse. If `S` is compact and has a self-map which is
homotopic to the identity and constant in a neighbourhood of the base point
(`TopComb.PointedGSpace.HasCollapse`), then it is a pointed `G`-homotopy equivalence
(`TopComb.PointedGSpace.exchange_comp_exchangeInv`,
`TopComb.PointedGSpace.exchangeInv_comp_exchange`). This applies to the spheres `S^A` of
representations `A` with bounded orbits (`TopComb.PointedGSpace.hasCollapse_repSphere`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint TauCeti

universe v u u₁ u₂ u₃ u₄

namespace TopComb

/-! ### Maps out of iterated smash products -/

namespace Smash

section Lift

variable {G : Type v} [Group G] {S A B T : Type*} [TopologicalSpace S] [MulAction G S] {s₀ : S}
  {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} [TopologicalSpace B] [MulAction G B] {b₀ : B}
  {hb₀ : ∀ g : G, g • b₀ = b₀} [TopologicalSpace T] {t₀ : T}

variable (ha₀ hb₀) in
/-- The continuous map `A ∧ B → T` of a map on `A × B` which is constant on the wedge. -/
def liftMap (F : A → B → T) (hF : Continuous fun p : A × B ↦ F p.1 p.2) (ha : ∀ b, F a₀ b = t₀)
    (hb : ∀ a, F a b₀ = t₀) : C(Smash ha₀ hb₀, T) :=
  AdjunctionSpace.desc ⟨fun p : A × B ↦ F p.1 p.2, hF⟩ (ContinuousMap.const _ t₀) (by
    rintro ⟨⟨a, b⟩, h | h⟩
    · obtain rfl : a = a₀ := h
      exact ha b
    · obtain rfl : b = b₀ := h
      exact hb a)

theorem liftMap_mk (F : A → B → T) (hF ha hb) (a : A) (b : B) :
    liftMap ha₀ hb₀ (t₀ := t₀) F hF ha hb (mk a b) = F a b := rfl

variable [MulAction G T]

/-- The pointed `G`-map `S ∧ (A ∧ B) → T` of a map on `S × A × B`, for locally compact `S`. -/
def desc₂ [LocallyCompactSpace S] (hs₀ : ∀ g : G, g • s₀ = s₀) (ha₀ : ∀ g : G, g • a₀ = a₀)
    (hb₀ : ∀ g : G, g • b₀ = b₀) (ht₀ : ∀ g : G, g • t₀ = t₀) (F : S → A → B → T)
    (hF : Continuous fun p : S × (A × B) ↦ F p.1 p.2.1 p.2.2)
    (hG : ∀ (g : G) s a b, F (g • s) (g • a) (g • b) = g • F s a b) (hs : ∀ a b, F s₀ a b = t₀)
    (ha : ∀ s b, F s a₀ b = t₀) (hb : ∀ s a, F s a b₀ = t₀) :
    PointedEquivariantMap G (Smash hs₀ (smul_base : ∀ g : G, g • (base : Smash ha₀ hb₀) = base)) T
      base t₀ :=
  desc hs₀ smul_base ht₀ (fun s ↦ liftMap ha₀ hb₀ (F s)
      (hF.comp (continuous_const.prodMk continuous_id)) (ha s) (hb s))
    (Smash.continuous_prod (W := S)
      (F := fun p : S × Smash ha₀ hb₀ ↦ liftMap ha₀ hb₀ (F p.1)
        (hF.comp (continuous_const.prodMk continuous_id)) (ha p.1) (hb p.1) p.2) hF)
    (fun g s z ↦ by
      induction z using Smash.mk_induction with
      | h a b => exact hG g s a b)
    (fun z ↦ by
      induction z using Smash.mk_induction with
      | h a b => exact hs a b)
    (fun s ↦ by
      have h : (base : Smash ha₀ hb₀) = mk a₀ b₀ := (mk_left b₀).symm
      rw [h]
      exact ha s b₀)

@[simp]
theorem desc₂_mk [LocallyCompactSpace S] (ht₀ : ∀ g : G, g • t₀ = t₀) (F : S → A → B → T)
    (hF hG hs ha hb) (s : S) (a : A) (b : B) :
    (desc₂ hs₀ ha₀ hb₀ ht₀ F hF hG hs ha hb).1 (mk s (mk a b)) = F s a b := rfl

omit [MulAction G T] in
/-- Two pointed `G`-maps on `S ∧ (A ∧ B)` which agree on the points `s ∧ (a ∧ b)` are equal. -/
theorem map_ext₂ [MulAction G T]
    {f₀ f₁ : PointedEquivariantMap G (Smash hs₀ (smul_base : ∀ g : G, g • (base : Smash ha₀ hb₀) =
      base)) T base t₀} (h : ∀ s a b, f₀.1 (mk s (mk a b)) = f₁.1 (mk s (mk a b))) : f₀ = f₁ :=
  Smash.map_ext fun s z ↦ by
    induction z using Smash.mk_induction with
    | h a b => exact h s a b

end Lift

/-! ### Products with a compact smash factor -/

section Compact

variable {G : Type v} [Group G] {S B E T : Type*} [TopologicalSpace S] [CompactSpace S]
  [MulAction G S] {s₀ : S} {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace B] [MulAction G B]
  {b₀ : B} {hb₀ : ∀ g : G, g • b₀ = b₀} [TopologicalSpace E] [TopologicalSpace T] {t₀ : T}

omit [CompactSpace S] in
/-- The image of an open subset of `S × B` which contains the wedge is open. -/
theorem isOpen_image_mk {W : Set (S × B)} (hW : IsOpen W)
    (h : (∀ p : S × B, p.1 = s₀ ∨ p.2 = b₀ → p ∈ W) ∨ ∀ p ∈ W, ¬ (p.1 = s₀ ∨ p.2 = b₀)) :
    IsOpen ((fun p : S × B ↦ (mk p.1 p.2 : Smash hs₀ hb₀)) '' W) := by
  have hq := isCollapse_mk hs₀ hb₀
  rw [← hq.isQuotientMap.isOpen_preimage]
  convert hW using 1
  ext p
  constructor
  · rintro ⟨q, hqW, h1⟩
    rcases hq.eq_of_map_eq q p h1 with rfl | ⟨h2, h3⟩
    · exact hqW
    · exact h.elim (fun h ↦ h p h3) fun h ↦ absurd h2 (h q hqW)
  · exact fun hp ↦ ⟨p, hp, rfl⟩

/-- Let `S` be compact. A function on `E × (S ∧ B)` which is continuous as a function on
`E × S × B` and constant for the points `s` in a neighbourhood of the base point is continuous,
for arbitrary spaces `E` and `B`. -/
theorem continuous_prod_of_collapse {F : E × Smash hs₀ hb₀ → T}
    (hF : Continuous fun p : E × (S × B) ↦ F (p.1, mk p.2.1 p.2.2)) (hbase : ∀ e, F (e, base) = t₀)
    {N : Set S} (hN : N ∈ 𝓝 s₀) (h : ∀ e, ∀ s ∈ N, ∀ b, F (e, mk s b) = t₀) : Continuous F := by
  refine continuous_def.2 fun O hO ↦ isOpen_iff_mem_nhds.2 ?_
  rintro ⟨e, z⟩ hz
  induction z using Smash.mk_induction with
  | h s b =>
  have hP := hO.preimage hF
  obtain ⟨Ne, hNe, M, hM, hNM⟩ := mem_nhds_prod_iff.1 (hP.mem_nhds (x := (e, (s, b))) hz)
  obtain ⟨M', hM'M, hM', hsM⟩ := mem_nhds_iff.1 hM
  by_cases ht : t₀ ∈ O
  · -- A tube about `{e} × S × {b₀}` is mapped to `O`.
    have h1 : ({e} : Set E) ×ˢ ((univ : Set S) ×ˢ ({b₀} : Set B)) ⊆
        (fun p : E × (S × B) ↦ F (p.1, mk p.2.1 p.2.2)) ⁻¹' O := by
      rintro ⟨e', s', b'⟩ ⟨rfl, -, rfl⟩
      change F (e', mk s' b') ∈ O
      rwa [mk_right, hbase]
    obtain ⟨Ne', W, hNe', hW, he', hbW, hNW⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_univ.prod isCompact_singleton) hP h1
    obtain ⟨S', W', -, hW', hS', hbW', hSW⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton hW hbW
    have hU : IsOpen (M' ∪ (interior N ×ˢ (univ : Set B) ∪ (univ : Set S) ×ˢ W')) :=
      hM'.union ((isOpen_interior.prod isOpen_univ).union (isOpen_univ.prod hW'))
    have hI := isOpen_image_mk (hs₀ := hs₀) (hb₀ := hb₀) hU (.inl fun p hp ↦ .inr (hp.imp
      (fun h ↦ ⟨by rw [h]; exact mem_interior_iff_mem_nhds.2 hN, mem_univ _⟩)
      fun h ↦ ⟨mem_univ _, hbW' h⟩))
    refine Filter.mem_of_superset (prod_mem_nhds (Filter.inter_mem hNe
      (hNe'.mem_nhds (he' rfl))) (hI.mem_nhds ⟨(s, b), .inl hsM, rfl⟩)) ?_
    rintro ⟨e', _⟩ ⟨⟨he1, he2⟩, ⟨s', b'⟩, hp, rfl⟩
    rcases hp with hp | hp | hp
    · exact hNM (⟨he1, hM'M hp⟩ : (e', (s', b')) ∈ Ne ×ˢ M)
    · change F (e', mk s' b') ∈ O
      rwa [h e' s' (interior_subset hp.1)]
    · exact hNW (⟨he2, hSW ⟨hS' (mem_univ _), hp.2⟩⟩ : (e', (s', b')) ∈ Ne' ×ˢ W)
  · -- The wedge is mapped to the complement of `O`.
    have hI := isOpen_image_mk (hs₀ := hs₀) (hb₀ := hb₀) hM' (.inr fun p hp h1 ↦ ht (by
      have h2 : F (e, mk p.1 p.2) ∈ O := hNM (⟨mem_of_mem_nhds hNe, hM'M hp⟩ : (e, p) ∈ Ne ×ˢ M)
      have h3 : (mk p.1 p.2 : Smash hs₀ hb₀) = base := Collapse.mk_of_mem h1
      rwa [h3, hbase] at h2))
    refine Filter.mem_of_superset (prod_mem_nhds hNe (hI.mem_nhds ⟨(s, b), hsM, rfl⟩)) ?_
    rintro ⟨e', _⟩ ⟨he1, ⟨s', b'⟩, hp, rfl⟩
    exact hNM (⟨he1, hM'M hp⟩ : (e', (s', b')) ∈ Ne ×ˢ M)

end Compact

end Smash

namespace PointedGSpace

variable {G : Type v} [Group G]

/-! ### Homotopy classes and their composition -/

/-- **The set `[A, B]⁰_G`** of pointed `G`-homotopy classes of pointed `G`-maps. -/
abbrev HoMap (A : PointedGSpace.{u₁} G) (B : PointedGSpace.{u₂} G) : Type (max u₁ u₂) :=
  PointedEquivariantHomotopyClasses G A B A.pt B.pt

namespace HoMap

variable {A : PointedGSpace.{u₁} G} {B : PointedGSpace.{u₂} G} {C : PointedGSpace.{u₃} G}
  {D : PointedGSpace.{u₄} G}

/-- The class of a pointed `G`-map. -/
abbrev of (f : PointedEquivariantMap G A B A.pt B.pt) : HoMap A B :=
  PointedEquivariantHomotopyClasses.mk f

theorem of_eq_of_homotopic {f g : PointedEquivariantMap G A B A.pt B.pt}
    (h : PointedEquivariantHomotopic f g) : of f = of g := Quotient.sound h

/-- The composite of two classes. -/
def comp (d : HoMap B C) (c : HoMap A B) : HoMap A C :=
  Quotient.map₂ (fun g f ↦ PointedEquivariantMap.comp g f)
    (fun _ _ h _ _ h' ↦ PointedEquivariantHomotopic.comp h h') d c

@[inherit_doc]
scoped infixr:80 " ⊚ " => HoMap.comp

theorem of_comp_of (g : PointedEquivariantMap G B C B.pt C.pt)
    (f : PointedEquivariantMap G A B A.pt B.pt) : of g ⊚ of f = of (g.comp f) := rfl

variable (A) in
/-- The class of the identity. -/
def id : HoMap A A := of (.id G A.pt)

variable (A B) in
/-- The class of the constant map. -/
def zero : HoMap A B := of (.const A.pt B.smul_pt)

@[simp]
theorem comp_id (c : HoMap A B) : c ⊚ id A = c := by
  induction c using Quotient.inductionOn with
  | h f => rfl

@[simp]
theorem id_comp (c : HoMap A B) : id B ⊚ c = c := by
  induction c using Quotient.inductionOn with
  | h f => rfl

theorem comp_assoc (e : HoMap C D) (d : HoMap B C) (c : HoMap A B) : (e ⊚ d) ⊚ c = e ⊚ d ⊚ c := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
  induction e using Quotient.inductionOn with
  | h k => rfl

@[simp]
theorem zero_comp (c : HoMap A B) : zero B C ⊚ c = zero A C := by
  induction c using Quotient.inductionOn with
  | h f => rfl

@[simp]
theorem comp_zero (d : HoMap B C) : d ⊚ zero A B = zero A C := by
  induction d using Quotient.inductionOn with
  | h f => exact congrArg of (Subtype.ext (EquivariantMap.ext fun _ ↦ f.2))

/-- Rewriting a composite inside a longer composite. -/
theorem comp_eq_comp_left {X : PointedGSpace.{u} G} {d : HoMap B C} {c : HoMap A B}
    {d' : HoMap D C} {c' : HoMap A D} (h : d ⊚ c = d' ⊚ c') (e : HoMap X A) :
    d ⊚ c ⊚ e = d' ⊚ c' ⊚ e := by
  rw [← comp_assoc, h, comp_assoc]

end HoMap

open scoped HoMap

open HoMap

/-! ### Smash products -/

/-- The smash product of two pointed `G`-spaces. -/
def smash (A : PointedGSpace.{u₁} G) (B : PointedGSpace.{u₂} G) : PointedGSpace.{max u₁ u₂} G :=
  ⟨Smash A.smul_pt B.smul_pt, Smash.base, Smash.smul_base⟩

/-- The point `a ∧ b` of `A ∧ B`. -/
def smk {A : PointedGSpace.{u₁} G} {B : PointedGSpace.{u₂} G} (a : A) (b : B) : A.smash B :=
  Smash.mk a b

section Functors

variable {A : PointedGSpace.{u₁} G} {A' : PointedGSpace.{u₂} G} {B : PointedGSpace.{u₃} G}
  {B' : PointedGSpace.{u₄} G}

theorem hom_ext {T : PointedGSpace.{u} G}
    {f₀ f₁ : PointedEquivariantMap G (A.smash B) T (A.smash B).pt T.pt}
    (h : ∀ a b, f₀.1 (smk a b) = f₁.1 (smk a b)) : f₀ = f₁ := Smash.map_ext h

theorem of_eq_of {T : PointedGSpace.{u} G}
    {f₀ f₁ : PointedEquivariantMap G (A.smash B) T (A.smash B).pt T.pt}
    (h : ∀ a b, f₀.1 (smk a b) = f₁.1 (smk a b)) : of f₀ = of f₁ := congrArg of (hom_ext h)

variable (A) in
/-- The map `id ∧ f : A ∧ B → A ∧ B'`. -/
def mapRight (f : PointedEquivariantMap G B B' B.pt B'.pt) :
    PointedEquivariantMap G (A.smash B) (A.smash B') (A.smash B).pt (A.smash B').pt :=
  smashMap A.smul_pt B.smul_pt B'.smul_pt f

variable (B) in
/-- The map `f ∧ id : A ∧ B → A' ∧ B`. -/
def mapLeft (f : PointedEquivariantMap G A A' A.pt A'.pt) :
    PointedEquivariantMap G (A.smash B) (A'.smash B) (A.smash B).pt (A'.smash B).pt :=
  smashLeft A.smul_pt A'.smul_pt B.smul_pt f

@[simp]
theorem mapRight_smk (f : PointedEquivariantMap G B B' B.pt B'.pt) (a : A) (b : B) :
    (mapRight A f).1 (smk a b) = smk a (f.1 b) := rfl

@[simp]
theorem mapLeft_smk (f : PointedEquivariantMap G A A' A.pt A'.pt) (a : A) (b : B) :
    (mapLeft B f).1 (smk a b) = smk (f.1 a) b := rfl

variable (A) in
/-- The map `[B, B']⁰_G → [A ∧ B, A ∧ B']⁰_G`. -/
def hoRight (c : HoMap B B') : HoMap (A.smash B) (A.smash B') :=
  smashClasses A.smul_pt B.smul_pt B'.smul_pt c

variable (B) in
/-- The map `[A, A']⁰_G → [A ∧ B, A' ∧ B]⁰_G`. -/
def hoLeft (c : HoMap A A') : HoMap (A.smash B) (A'.smash B) :=
  Quotient.map (mapLeft B) (fun _ _ h ↦ smashLeft_homotopic A.smul_pt A'.smul_pt B.smul_pt h) c

theorem hoRight_of (f : PointedEquivariantMap G B B' B.pt B'.pt) :
    hoRight A (of f) = of (mapRight A f) := rfl

theorem hoLeft_of (f : PointedEquivariantMap G A A' A.pt A'.pt) :
    hoLeft B (of f) = of (mapLeft B f) := rfl

@[simp]
theorem hoRight_id : hoRight A (HoMap.id B) = HoMap.id (A.smash B) :=
  of_eq_of (f₀ := mapRight A (.id G B.pt)) (f₁ := .id G (A.smash B).pt) fun _ _ ↦ rfl

@[simp]
theorem hoLeft_id : hoLeft B (HoMap.id A) = HoMap.id (A.smash B) :=
  of_eq_of (f₀ := mapLeft B (.id G A.pt)) (f₁ := .id G (A.smash B).pt) fun _ _ ↦ rfl

theorem hoRight_comp {B'' : PointedGSpace.{u} G} (d : HoMap B' B'') (c : HoMap B B') :
    hoRight A (d ⊚ c) = hoRight A d ⊚ hoRight A c := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    exact of_eq_of (f₀ := mapRight A (g.comp f)) (f₁ := (mapRight A g).comp (mapRight A f))
      fun _ _ ↦ rfl

theorem hoLeft_comp {A'' : PointedGSpace.{u} G} (d : HoMap A' A'') (c : HoMap A A') :
    hoLeft B (d ⊚ c) = hoLeft B d ⊚ hoLeft B c := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    exact of_eq_of (f₀ := mapLeft B (g.comp f)) (f₁ := (mapLeft B g).comp (mapLeft B f))
      fun _ _ ↦ rfl

@[simp]
theorem hoRight_zero : hoRight A (zero B B') = zero (A.smash B) (A.smash B') :=
  of_eq_of (f₀ := mapRight A (.const B.pt B'.smul_pt))
    (f₁ := .const (A.smash B).pt (A.smash B').smul_pt) fun a _ ↦ Smash.mk_right a

/-- The maps `f ∧ id` and `id ∧ g` commute. -/
theorem hoLeft_hoRight (c : HoMap A A') (d : HoMap B B') :
    hoLeft B' c ⊚ hoRight A d = hoRight A' d ⊚ hoLeft B c := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    exact of_eq_of (f₀ := (mapLeft B' f).comp (mapRight A g))
      (f₁ := (mapRight A' g).comp (mapLeft B f)) fun _ _ ↦ rfl

end Functors

/-! ### Associativity and exchange -/

section Assoc

variable (S : PointedGSpace.{u₁} G) [LocallyCompactSpace S] (A : PointedGSpace.{u₂} G)
  (B : PointedGSpace.{u₃} G)

/-- **The map** `S ∧ (A ∧ B) → (S ∧ A) ∧ B`, for locally compact `S`. -/
def assocLeft : PointedEquivariantMap G (S.smash (A.smash B)) ((S.smash A).smash B)
    (S.smash (A.smash B)).pt ((S.smash A).smash B).pt :=
  Smash.desc₂ S.smul_pt A.smul_pt B.smul_pt ((S.smash A).smash B).smul_pt
    (fun s a b ↦ smk (A := S.smash A) (smk s a) b)
    (Collapse.continuous_mk.comp ((Collapse.continuous_mk.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
    (fun _ _ _ _ ↦ rfl) (fun a b ↦ (congrArg (fun z : S.smash A ↦ smk z b)
      (Smash.mk_left a)).trans (Smash.mk_left b))
    (fun s b ↦ (congrArg (fun z : S.smash A ↦ smk z b) (Smash.mk_right s)).trans (Smash.mk_left b))
    fun _ _ ↦ Smash.mk_right _

/-- **The exchange** `S ∧ (A ∧ B) → A ∧ (S ∧ B)`, for locally compact `S`. -/
def exchange : PointedEquivariantMap G (S.smash (A.smash B)) (A.smash (S.smash B))
    (S.smash (A.smash B)).pt (A.smash (S.smash B)).pt :=
  Smash.desc₂ S.smul_pt A.smul_pt B.smul_pt (A.smash (S.smash B)).smul_pt
    (fun s a b ↦ smk (B := S.smash B) a (smk s b))
    (Collapse.continuous_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      (Collapse.continuous_mk.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
    (fun _ _ _ _ ↦ rfl)
    (fun a b ↦ (congrArg (fun z : S.smash B ↦ smk a z) (Smash.mk_left b)).trans (Smash.mk_right a))
    (fun _ _ ↦ Smash.mk_left _)
    fun s a ↦ (congrArg (fun z : S.smash B ↦ smk a z) (Smash.mk_right s)).trans (Smash.mk_right a)

variable {S A B}

theorem assocLeft_smk (s : S) (a : A) (b : B) :
    (assocLeft S A B).1 (smk s (smk a b)) = smk (smk s a) b := rfl

theorem exchange_smk (s : S) (a : A) (b : B) :
    (exchange S A B).1 (smk s (smk a b)) = smk a (smk s b) := rfl

/-- Two pointed `G`-maps on `S ∧ (A ∧ B)` which agree on the points `s ∧ (a ∧ b)` are equal. -/
theorem hom_ext₂ {S : PointedGSpace.{u₁} G} {T : PointedGSpace.{u} G}
    {f₀ f₁ : PointedEquivariantMap G (S.smash (A.smash B)) T (S.smash (A.smash B)).pt T.pt}
    (h : ∀ s a b, f₀.1 (smk s (smk a b)) = f₁.1 (smk s (smk a b))) : f₀ = f₁ :=
  Smash.map_ext₂ h

/-- Two pointed `G`-maps on `S ∧ (S' ∧ (A ∧ B))` which agree on the points `s ∧ (s' ∧ (a ∧ b))` are
equal. -/
theorem hom_ext₃ {S : PointedGSpace.{u₁} G} {S' : PointedGSpace.{u₄} G} {T : PointedGSpace.{u} G}
    {f₀ f₁ : PointedEquivariantMap G (S.smash (S'.smash (A.smash B))) T
      (S.smash (S'.smash (A.smash B))).pt T.pt}
    (h : ∀ s s' a b, f₀.1 (smk s (smk s' (smk a b))) = f₁.1 (smk s (smk s' (smk a b)))) :
    f₀ = f₁ :=
  hom_ext₂ fun s s' z ↦ by
    induction z using Smash.mk_induction with
    | h a b => exact h s s' a b

/-- The exchange `S ∧ (A ∧ B) → A ∧ (S ∧ B)` is natural in `A` and `B`. -/
theorem exchange_naturality {A' : PointedGSpace.{u₂} G} {B' : PointedGSpace.{u₃} G}
    (f : PointedEquivariantMap G A A' A.pt A'.pt) (g : PointedEquivariantMap G B B' B.pt B'.pt) :
    (exchange S A' B').comp (mapRight S ((mapRight A' g).comp (mapLeft B f))) =
      ((mapRight A' (mapRight S g)).comp (mapLeft (S.smash B) f)).comp (exchange S A B) :=
  hom_ext₂ fun _ _ _ ↦ rfl

end Assoc

/-! ### The homotopy inverse of the exchange -/

/-- The condition that the pointed `G`-space `S` has a pointed `G`-map `ρ : S → S` which is
homotopic to the identity and constant in a neighbourhood of the base point. -/
def HasCollapse (S : PointedGSpace.{u} G) : Prop :=
  ∃ ρ : PointedEquivariantMap G S S S.pt S.pt, PointedEquivariantHomotopic ρ (.id G S.pt) ∧
    ∃ N ∈ 𝓝 S.pt, ∀ s ∈ N, ρ.1 s = S.pt

section Inverse

variable (S : PointedGSpace.{u₁} G) [CompactSpace S] [LocallyCompactSpace S] (hS : S.HasCollapse)
  (A : PointedGSpace.{u₂} G) (B : PointedGSpace.{u₃} G)

/-- **The homotopy inverse** `A ∧ (S ∧ B) → S ∧ (A ∧ B)`, `a ∧ (s ∧ b) ↦ ρ(s) ∧ (a ∧ b)`, of the
exchange. -/
def exchangeInv : PointedEquivariantMap G (A.smash (S.smash B)) (S.smash (A.smash B))
    (A.smash (S.smash B)).pt (S.smash (A.smash B)).pt :=
  Smash.desc A.smul_pt (S.smash B).smul_pt (S.smash (A.smash B)).smul_pt
    (fun a ↦ Smash.liftMap S.smul_pt B.smul_pt (t₀ := (S.smash (A.smash B)).pt)
      (fun s b ↦ smk (hS.choose.1 s) (smk a b))
      (Collapse.continuous_mk.comp ((hS.choose.1.continuous.comp continuous_fst).prodMk
        (Collapse.continuous_mk.comp (continuous_const.prodMk continuous_snd))))
      (fun b ↦ (congrArg (smk · (smk a b)) hS.choose.2).trans (Smash.mk_left _))
      fun _ ↦ (congrArg (smk _) (Smash.mk_right a)).trans (Smash.mk_right _))
    (by
      obtain ⟨N, hN, h⟩ := hS.choose_spec.2
      refine Smash.continuous_prod_of_collapse (t₀ := (S.smash (A.smash B)).pt) ?_ (fun a ↦ ?_) hN
        fun a s hs b ↦ ?_
      · exact Collapse.continuous_mk.comp ((hS.choose.1.continuous.comp
          (continuous_fst.comp continuous_snd)).prodMk (Collapse.continuous_mk.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      · rfl
      · exact (congrArg (smk · (smk a b)) (h s hs)).trans (Smash.mk_left _))
    (fun g a z ↦ by
      induction z using Smash.mk_induction with
      | h s b => exact congrArg (smk · (smk (g • a) (g • b))) (hS.choose.1.map_smul g s))
    (fun z ↦ by
      induction z using Smash.mk_induction with
      | h s b => exact (congrArg (smk _) (Smash.mk_left b)).trans (Smash.mk_right _))
    fun _ ↦ rfl

omit [LocallyCompactSpace S] in
theorem exchangeInv_smk (a : A) (s : S) (b : B) :
    (exchangeInv S hS A B).1 (smk a (smk s b)) = smk (hS.choose.1 s) (smk a b) := rfl

/-- The exchange has a right inverse up to homotopy. -/
theorem exchange_comp_exchangeInv :
    of (exchange S A B) ⊚ of (exchangeInv S hS A B) = HoMap.id _ := by
  have h1 : (exchange S A B).comp (exchangeInv S hS A B) =
      mapRight A (mapLeft B hS.choose) := hom_ext₂ fun _ _ _ ↦ rfl
  have h2 : of hS.choose = HoMap.id S := Quotient.sound hS.choose_spec.1
  rw [of_comp_of, h1, ← hoRight_of, ← hoLeft_of, h2, hoLeft_id, hoRight_id]

/-- The exchange has a left inverse up to homotopy. -/
theorem exchangeInv_comp_exchange :
    of (exchangeInv S hS A B) ⊚ of (exchange S A B) = HoMap.id _ := by
  have h1 : (exchangeInv S hS A B).comp (exchange S A B) = mapLeft (A.smash B) hS.choose :=
    hom_ext₂ fun _ _ _ ↦ rfl
  have h2 : of hS.choose = HoMap.id S := Quotient.sound hS.choose_spec.1
  rw [of_comp_of, h1, ← hoLeft_of, h2, hoLeft_id]

end Inverse

end PointedGSpace

end TopComb
