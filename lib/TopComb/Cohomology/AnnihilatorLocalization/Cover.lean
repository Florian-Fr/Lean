module

public import TopComb.Cohomology.PairLocalization
public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Localization along an open cover by sets with annihilated cohomology

Let `E` be a space over `BG`, let `S` be a multiplicative set of homogeneous classes of `H*(BG; k)`
and `M` a `k`-module. An open set `U ⊆ E` is `S`-torsion if some `s ∈ S` annihilates `H*(W; M)` for
all `W ⊆ U`. If `E` is the union of an open set `V` and finitely many open `S`-torsion sets, then
`H*(E; M) → H*(V; M)` becomes an isomorphism after inverting `S`
(`TopComb.CoverLocalization.localization`). In contrast to `TopComb.borelLocalization_of_openCover`,
no class of `S` is assumed to vanish on the sets of the cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti AlgebraicTopology Topology Set

namespace TopComb.CoverLocalization

open PairLocalization

variable {G : Type} [Group G] {k : Type} [CommRing k] {M : ModuleCat.{0} k}

local notation "𝕜" => (ModuleCat.of k k)
local notation "BG" => TopCat.of (classifyingSpace G)

variable {X Y : TopCat.{0}} {P Q : TopPair.{0}} {n m : ℕ}

/-- The product of two homogeneous classes of `H*(BG; k)`. -/
def mul (s t : BorelClass G k) : BorelClass G k :=
  ⟨s.1 + t.1, (TopCat.of (classifyingSpace G)).singularCup k (R := 𝕜) (M := 𝕜)
    (λ_ 𝕜).inv (λ_ 𝕜).hom s.1 t.1 _ rfl s.2 t.2⟩

theorem mul_mem {S : Set (BorelClass G k)} (hS : IsMultiplicative S) {s t : BorelClass G k}
    (hs : s ∈ S) (ht : t ∈ S) : mul s t ∈ S := hS.mul_mem s hs t ht _ rfl

/-- Action of a homogeneous class on absolute cohomology, with a free name for the degree. -/
def absCup (p : X ⟶ BG) (s : BorelClass G k) (h : s.1 + n = m) : H M X n →ₗ[k] H M X m :=
  X.singularCup k (λ_ 𝕜).inv (λ_ M).hom s.1 n m h (pull 𝕜 p s.1 s.2)

theorem absCup_mul (p : X ⟶ BG) (s t : BorelClass G k) {l : ℕ} (h : t.1 + n = m)
    (h' : s.1 + m = l) (h'' : (mul s t).1 + n = l) (x : H M X n) :
    absCup p (mul s t) h'' x = absCup p s h' (absCup p t h x) := by
  unfold absCup mul pull
  dsimp only
  rw [← TopCat.singularCup_naturality]
  exact X.singularCup_assoc k (by monoidal) (by monoidal) rfl h'' h h' _ _ _

theorem pull_absCup (f : X ⟶ Y) (p : Y ⟶ BG) (s : BorelClass G k) (h : s.1 + n = m) (x : H M Y n) :
    pull M f _ (absCup p s h x) = absCup (f ≫ p) s h (pull M f n x) := by
  subst h
  exact pull_act f p s x

theorem forget_cup' (p : P.fst ⟶ BG) (s : BorelClass G k) (h : s.1 + n = m) (x : R M P n) :
    forget M P _ (cup M P p s h x) = absCup p s h (forget M P n x) := by
  subst h
  exact forget_cup p s x

/-- The class `x` is annihilated by an element of `S`. -/
def Torsion (S : Set (BorelClass G k)) (p : X ⟶ BG) (x : H M X n) : Prop :=
  ∃ s ∈ S, ∀ (m : ℕ) (h : s.1 + n = m), absCup p s h x = 0

theorem Torsion.of_absCup {S : Set (BorelClass G k)} (hS : IsMultiplicative S) {p : X ⟶ BG}
    {x : H M X n} {s : BorelClass G k} (hs : s ∈ S) (h : s.1 + n = m)
    (hx : Torsion S p (absCup p s h x)) : Torsion S p x := by
  obtain ⟨t, ht, H⟩ := hx
  refine ⟨mul t s, mul_mem hS ht hs, fun l hl ↦ ?_⟩
  have hl' : t.1 + s.1 + n = l := hl
  rw [absCup_mul p t s h (by omega) hl]
  exact H l _

/-- The class `s` annihilates `H*(X; M)`. -/
def Annihilates (M : ModuleCat.{0} k) (p : X ⟶ BG) (s : BorelClass G k) : Prop :=
  ∀ (n m : ℕ) (h : s.1 + n = m) (x : H M X n), absCup p s h x = 0

/-- If `s` annihilates the cohomology of both spaces of a pair, its square annihilates the relative
cohomology. -/
theorem cup_cup_eq_zero (p : P.fst ⟶ BG) (s : BorelClass G k) (h₁ : Annihilates M p s)
    (h₂ : Annihilates M (P.map ≫ p) s) {l : ℕ} (h : s.1 + n = m) (h' : s.1 + m = l)
    (x : R M P n) : cup M P p s h' (cup M P p s h x) = 0 := by
  have h3 : forget M P m (cup M P p s h x) = 0 := by rw [forget_cup', h₁]
  subst h'
  cases m with
  | zero => rw [forget_zero_inj h3, map_zero]
  | succ m =>
    obtain ⟨y, hy⟩ := lift_delta h3
    rw [← hy, cup_delta]
    have h4 : act M (P.map ≫ p) s m y = 0 := h₂ m _ rfl y
    rw [h4, map_zero, smul_zero]

section Subsets

variable {E : Type} [TopologicalSpace E]
  (ρ : TopCat.of E ⟶ TopCat.of (classifyingSpace G))

/-- The restriction of the map to `BG` to a subset. -/
abbrev over (W : Set E) : TopCat.of W ⟶ BG := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ ρ

/-- The inclusion of subsets. -/
abbrev incl {V W : Set E} (h : V ⊆ W) : TopCat.of V ⟶ TopCat.of W :=
  TopCat.ofHom (ContinuousMap.inclusion h)

/-- The class `s` annihilates the cohomology of all subsets of `U`. -/
def Kills (M : ModuleCat.{0} k) (s : BorelClass G k) (U : Set E) : Prop :=
  ∀ W ⊆ U, Annihilates M (over ρ W) s

variable {ρ}

/-- The restriction `H*(V ∪ D; M) → H*(V; M)`: some multiple of a class of the kernel is zero, and
some multiple of every class of `V` extends. -/
theorem step {S : Set (BorelClass G k)} (hS : IsMultiplicative S) {V D : Set E} (hV : IsOpen V)
    (hD : IsOpen D) {s : BorelClass G k} (hs : s ∈ S) (hsD : Kills ρ M s D) :
    (∀ n (x : H M (TopCat.of ↥(V ∪ D)) n), pull M (incl subset_union_left) n x = 0 →
      Torsion S (over ρ (V ∪ D)) x) ∧
    ∀ n (y : H M (TopCat.of V) n), ∃ t ∈ S, ∃ (m : ℕ) (h : t.1 + n = m),
      ∃ x : H M (TopCat.of ↥(V ∪ D)) m,
        pull M (incl subset_union_left) m x = absCup (over ρ V) t h y := by
  let P : TopPair.{0} :=
    TopPair.ofInclusion (X := TopCat.of E) (subset_union_left (s := V) (t := D))
  let Q : TopPair.{0} :=
    TopPair.ofInclusion (X := TopCat.of E) (inter_subset_right (s := V) (t := D))
  let f : Q ⟶ P := TopPair.ofHom (X := Q) (Y := P) (incl subset_union_right)
    (incl inter_subset_left) (TopCat.ext fun _ ↦ rfl)
  let p : P.fst ⟶ BG := over ρ (V ∪ D)
  have hiso (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := 𝕜) (k := k) (M := M) f n) := by
    refine TopPair.isIso_singularCohomologyMap_of_open_cover f (IsEmbedding.inclusion
      (subset_union_right (s := V) (t := D))) ?_
      (fun i : Bool ↦ if i then (Subtype.val ⁻¹' V : Set ↥(V ∪ D)) else
        (Subtype.val ⁻¹' D : Set ↥(V ∪ D))) ?_ ?_ ?_ n
    · have h0 (x : ↥D) (y : ↥V) (h : (y : E) = x) :
          ∃ z : ↥(V ∩ D), ContinuousMap.inclusion inter_subset_right z = x :=
        ⟨⟨x, h ▸ y.2, x.2⟩, rfl⟩
      exact fun x hx ↦ Exists.elim hx fun y hy ↦ h0 x y (congrArg Subtype.val hy)
    · rintro (_ | _)
      · exact hD.preimage continuous_subtype_val
      · exact hV.preimage continuous_subtype_val
    · refine eq_univ_of_forall fun (x : ↥(V ∪ D)) ↦ mem_iUnion.2 ?_
      rcases x.2 with hx | hx
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
    · rintro (_ | _)
      · exact Or.inr fun (x : ↥(V ∪ D)) hx ↦ ⟨(⟨x, hx⟩ : ↥D), rfl⟩
      · exact Or.inl fun (x : ↥(V ∪ D)) hx ↦ ⟨(⟨x, hx⟩ : ↥V), rfl⟩
  have key {n m l : ℕ} (h : s.1 + n = m) (h' : s.1 + m = l) (z : R M P n) :
      cup M P p s h' (cup M P p s h z) = 0 := by
    subst h h'
    refine (ConcreteCategory.bijective_of_isIso
      (TopPair.singularCohomologyMap (R := 𝕜) (k := k) (M := M) f _)).1 ?_
    refine Eq.trans ?_ (map_zero _).symm
    refine (rel_cup f p s _).trans ((congrArg _ (rel_cup f p s z)).trans ?_)
    exact cup_cup_eq_zero (P := Q) (TopPair.Hom.fst f ≫ p) s (hsD D subset_rfl)
      (hsD (V ∩ D) inter_subset_right) rfl rfl _
  refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := lift_forget (P := P) hx
    refine ⟨mul s s, mul_mem hS hs hs, fun m h ↦ ?_⟩
    have h1 : s.1 + s.1 + n = m := h
    refine (absCup_mul p s s rfl (by omega) h _).trans ?_
    have h2 := congrArg (forget M P m) (key (show s.1 + n = _ from rfl) (by omega) z)
    rw [forget_cup', forget_cup', map_zero] at h2
    exact h2
  · have h1 : delta M P _ (act M (P.map ≫ p) s _ (act M (P.map ≫ p) s n y)) = 0 := by
      have h2 := key (m := s.1 + n + 1) (l := s.1 + (s.1 + n) + 1) rfl rfl (delta M P n y)
      have h3 := cup_delta (P := P) p s y
      have h4 := cup_delta (P := P) p s (act M (P.map ≫ p) s n y)
      rw [h3, map_zsmul, h4, smul_smul] at h2
      rcases neg_one_pow_eq_or ℤ s.1 with h3 | h3 <;> rw [h3] at h2 <;> simpa using h2
    obtain ⟨x, hx⟩ := lift_restrict h1
    refine ⟨mul s s, mul_mem hS hs hs, s.1 + (s.1 + n), Nat.add_assoc _ _ _, x, ?_⟩
    exact hx.trans (absCup_mul (P.map ≫ p) s s rfl rfl _ y).symm

/-- The union of `V` and the members of a list of sets. -/
def fill (V : Set E) : List (Set E) → Set E
  | [] => V
  | D :: l => fill (V ∪ D) l

omit [TopologicalSpace E] in
theorem subset_fill (V : Set E) : ∀ l : List (Set E), V ⊆ fill V l
  | [] => subset_rfl
  | _ :: l => subset_union_left.trans (subset_fill _ l)

omit [TopologicalSpace E] in
theorem mem_fill {V : Set E} {l : List (Set E)} {x : E} (h : x ∈ V ∨ ∃ D ∈ l, x ∈ D) :
    x ∈ fill V l := by
  induction l generalizing V with
  | nil => simpa [fill] using h
  | cons D l ih =>
    refine ih ?_
    rcases h with h | ⟨D', hD', hx⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.1 hD' with rfl | h'
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨D', h', hx⟩

theorem pull_incl_incl {U V W : Set E} (h : U ⊆ V) (h' : V ⊆ W) (x : H M (TopCat.of W) n) :
    pull M (incl h) n (pull M (incl h') n x) = pull M (incl (h.trans h')) n x :=
  (singularCohomologyMap_comp_apply M (ContinuousMap.inclusion h) (ContinuousMap.inclusion h')
    x).symm

/-- **Localization along a finite cover**: the statements of `TopComb.CoverLocalization.step` for
the inclusion of `V` into the union of `V` and finitely many open `S`-torsion sets. -/
theorem fill_localization {S : Set (BorelClass G k)} (hS : IsMultiplicative S)
    (l : List (Set E)) (hl : ∀ D ∈ l, IsOpen D ∧ ∃ s ∈ S, Kills ρ M s D) {V : Set E}
    (hV : IsOpen V) :
    (∀ n (x : H M (TopCat.of ↥(fill V l)) n), pull M (incl (subset_fill V l)) n x = 0 →
      Torsion S (over ρ (fill V l)) x) ∧
    ∀ n (y : H M (TopCat.of V) n), ∃ t ∈ S, ∃ (m : ℕ) (h : t.1 + n = m),
      ∃ x : H M (TopCat.of ↥(fill V l)) m,
        pull M (incl (subset_fill V l)) m x = absCup (over ρ V) t h y := by
  induction l generalizing V with
  | nil =>
    refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
    · have h0 : x = 0 := (ConcreteCategory.congr_hom
        (TopCat.singularCohomologyMap_id (R := 𝕜) (k := k) (M := M) _ n) x).symm.trans hx
      exact ⟨_, hS.one_mem, fun m h ↦ by rw [h0, map_zero]⟩
    · exact ⟨_, hS.one_mem, _, rfl, absCup (over ρ V) _ rfl y, ConcreteCategory.congr_hom
        (TopCat.singularCohomologyMap_id (R := 𝕜) (k := k) (M := M) _ _) _⟩
  | cons D l ih =>
    obtain ⟨hD, s, hs, hsD⟩ := hl D List.mem_cons_self
    obtain ⟨h1, h2⟩ := step hS hV hD hs hsD
    obtain ⟨h3, h4⟩ := ih (fun D' h ↦ hl D' (List.mem_cons_of_mem _ h)) (hV.union hD)
    have hle : V ⊆ V ∪ D := subset_union_left
    refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
    · obtain ⟨t, ht, H⟩ := h1 n (pull M (incl (subset_fill (V ∪ D) l)) n x)
        ((pull_incl_incl hle _ x).trans hx)
      refine Torsion.of_absCup hS ht rfl (h3 _ _ ?_)
      exact (pull_absCup (incl (subset_fill (V ∪ D) l)) (over ρ (fill (V ∪ D) l)) t rfl x).trans
        (H _ rfl)
    · obtain ⟨t, ht, m, h, z, hz⟩ := h2 n y
      obtain ⟨t', ht', m', h', x, hx⟩ := h4 m z
      refine ⟨mul t' t, mul_mem hS ht' ht, m', (Nat.add_assoc _ _ _).trans (by omega), x, ?_⟩
      refine (pull_incl_incl hle (subset_fill (V ∪ D) l) x).symm.trans ?_
      refine (congrArg (pull M (incl hle) m') hx).trans ?_
      refine (pull_absCup (incl hle) (over ρ (V ∪ D)) t' h' z).trans ?_
      refine Eq.trans ?_ (absCup_mul (over ρ V) t' t h h' _ y).symm
      exact congrArg (absCup (over ρ V) t' h') hz

theorem bijective_pull_subtypeVal_of_eq_univ {W : Set E} (hW : W = univ) (n : ℕ) :
    Function.Bijective (pull M (TopCat.ofHom (ContinuousMap.subtypeVal W)) n) := by
  subst hW
  have : IsIso (TopCat.singularCohomologyMap (R := 𝕜) (k := k) (M := M)
      (TopCat.ofHom (ContinuousMap.subtypeVal (univ : Set E))) n) :=
    (Homeomorph.Set.univ E).toHomotopyEquiv.isIso_singularCohomologyMap 𝕜 k M n
  exact ConcreteCategory.bijective_of_isIso _

/-- **Localization along a finite cover of the whole space.** Let `E` be the union of an open set
`V` and finitely many open sets `D`, each with a class of `S` that annihilates the cohomology of all
subsets of `D`. A class of `E` that vanishes on `V` is annihilated by an element of `S`, and some
`S`-multiple of every class of `V` extends to `E`. -/
theorem localization {S : Set (BorelClass G k)} (hS : IsMultiplicative S)
    (l : List (Set E)) (hl : ∀ D ∈ l, IsOpen D ∧ ∃ s ∈ S, Kills ρ M s D) {V : Set E}
    (hV : IsOpen V) (hcov : ∀ x, x ∈ V ∨ ∃ D ∈ l, x ∈ D) :
    (∀ n (x : H M (TopCat.of E) n),
      pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) n x = 0 → Torsion S ρ x) ∧
    ∀ n (y : H M (TopCat.of V) n), ∃ t ∈ S, ∃ (m : ℕ) (h : t.1 + n = m),
      ∃ x : H M (TopCat.of E) m, pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) m x =
        absCup (over ρ V) t h y := by
  have hW : fill V l = univ := eq_univ_of_forall fun x ↦ mem_fill (hcov x)
  let j : TopCat.of ↥(fill V l) ⟶ TopCat.of E := TopCat.ofHom (ContinuousMap.subtypeVal _)
  have hj {n : ℕ} (x : H M (TopCat.of E) n) : pull M (incl (subset_fill V l)) n (pull M j n x) =
      pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) n x :=
    (singularCohomologyMap_comp_apply M (ContinuousMap.inclusion (subset_fill V l))
      (ContinuousMap.subtypeVal _) x).symm
  obtain ⟨h1, h2⟩ := fill_localization (ρ := ρ) (M := M) hS l hl hV
  refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
  · obtain ⟨t, ht, H⟩ := h1 n (pull M j n x) ((hj x).trans hx)
    refine ⟨t, ht, fun m h ↦ (bijective_pull_subtypeVal_of_eq_univ (M := M) hW m).1 ?_⟩
    exact ((pull_absCup j ρ t h x).trans (H m h)).trans (map_zero _).symm
  · obtain ⟨t, ht, m, h, z, hz⟩ := h2 n y
    obtain ⟨x, rfl⟩ := (bijective_pull_subtypeVal_of_eq_univ (M := M) hW m).2 z
    exact ⟨t, ht, m, h, x, (hj x).symm.trans hz⟩

end Subsets

end TopComb.CoverLocalization
