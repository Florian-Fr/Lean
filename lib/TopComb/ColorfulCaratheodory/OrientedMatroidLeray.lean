module

public import TopComb.Leray.NonContainment
public import TopComb.OrientedMatroid.Acyclic
import TopComb.OrientedMatroid.Pseudosphere

/-!
# The complexes of an oriented matroid that avoid zero or an element

Let `M` be an oriented matroid of rank `r` on a finite set `E`. A set *contains a positive circuit*
if it contains the support of a circuit without negative elements. For the oriented matroid of a
family of vectors `A e` this means that `0` is in the convex hull of the vectors of the set, and
`v₀ ∈ M.hull U` means that `A v₀` is in the convex cone of the vectors `A u`, `u ∈ U`.

## Main definitions

* `OrientedMatroid.ContainsPosCircuit M U`: the set `U` contains a positive circuit.
* `OrientedMatroid.supportComplex M`: the complex of the finite sets without positive circuit.
* `OrientedMatroid.avoidingComplex M v₀`: the complex of the finite sets `U` with `v₀ ∉ M.hull U`.

## Main results

* `OrientedMatroid.containsPosCircuit_iff`: a set contains a positive circuit if and only if no
  covector is `1` on it.
* `OrientedMatroid.isPredLeray_avoidingComplex`: **the element-avoiding complex is `(r - 1)`-Leray**
  over every commutative ring.
* `OrientedMatroid.isNearPredLeray_supportComplex`: **the support complex is near-`(r - 1)`-Leray**
  over every commutative ring.

## Proof

Fix an element `v`, a sign `σ ≠ 0`, a set `P` of signs that is `{1}` or `{0, 1}`, and a set `S` of
elements, and consider the complex of the sets `U` for which some covector is `σ` at `v` and has
values in `P` on `S ∪ U`. The links of the two complexes above are of this kind. The subcomplex
induced on a set `W` has no reduced homology in the degrees at least `r - 1`. This is proved by
induction on `r` and on `W`. In the step from `W` to `W ∪ {e}` the deletion of `e` is the complex on
`W`, and the link of `e` is the complex on `W` for `S ∪ {e}`. By the exact sequence of a vertex it
is sufficient that the link injects into the deletion in degree `r - 2`. The deletion is the union
of the link and of the complex of the sets with a covector that is not `1` at `e`, and by
elimination the intersection of these two complexes is the complex of the contraction of `e`, which
has rank `r - 1`. So the injectivity follows from the Mayer–Vietoris argument.

## References

* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
* A. F. Holmsen, *The intersection of a matroid and an oriented matroid*, Adv. Math. 290 (2016),
  1–14.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb

/-! ### A Mayer–Vietoris argument for injectivity -/

/-- Let `A` and `B` be complexes such that the cycles of `A ∩ B` with `n` vertices bound. Then the
cycles of `A` with `n` vertices that bound in `A ∪ B` bound in `A`. -/
theorem Leray.boundsIn_union {α : Type*} [LinearOrder α] {R : Type*} [CommRing R]
    {A B : Set (Finset α)} (hA : IsLowerSet A) (hB : IsLowerSet B) {n : ℕ}
    (h : Acyc R (A ∩ B) n) : Leray.BoundsIn R A (A ∪ B) n := by
  classical
  rintro z hz hbz ⟨y, hy, hyz⟩
  let y₁ := y.filter (· ∈ A)
  let y₂ := y - y₁
  have hy₁ : supp R A (n + 1) y₁ := by
    rw [supp_iff]
    intro s hs
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with h
    · exact ⟨h, ((supp_iff R).1 hy s hs).2⟩
    · exact absurd rfl hs
  have hy₂ : supp R B (n + 1) y₂ := by
    rw [supp_iff]
    intro s hs
    simp only [y₂, Finsupp.sub_apply, y₁, Finsupp.filter_apply] at hs
    split_ifs at hs with h
    · exact absurd (sub_self _) hs
    · rw [sub_zero] at hs
      obtain ⟨h1, h2⟩ := (supp_iff R).1 hy s hs
      exact ⟨h1.resolve_left h, h2⟩
  have hb : bd R y₂ = z - bd R y₁ := by rw [map_sub, hyz]
  have h1 : supp R (A ∩ B) n (bd R y₂) := by
    have h2 := supp_bd R (fun s hs t ht => hB ht hs) hy₂
    have h3 := supp_sub R hz (supp_bd R (fun s hs t ht => hA ht hs) hy₁)
    rw [← hb] at h3
    rw [supp_iff] at h2 h3 ⊢
    exact fun s hs => ⟨⟨(h3 s hs).1, (h2 s hs).1⟩, (h2 s hs).2⟩
  obtain ⟨u, hu, hbu⟩ := h _ h1 (bd_bd R y₂)
  refine ⟨y₁ + u, supp_add R hy₁ (supp_mono R Set.inter_subset_left hu), ?_⟩
  rw [map_add, hbu, hb]
  abel

namespace OrientedMatroid

open SignVector

variable {E : Type*} {M : OrientedMatroid E} {X Y : E → SignType} {U W : Set E} {v v₀ e : E}

/-! ### Positive circuits -/

/-- The set `U` contains a positive circuit of `M`: the support of some circuit without negative
elements is a subset of `U`. -/
def ContainsPosCircuit (M : OrientedMatroid E) (U : Set E) : Prop :=
  ∃ C ∈ M.circuits, (∀ e, 0 ≤ C e) ∧ ∀ e, C e ≠ 0 → e ∈ U

theorem ContainsPosCircuit.mono (h : M.ContainsPosCircuit U) (hUW : U ⊆ W) :
    M.ContainsPosCircuit W :=
  let ⟨C, hC, h0, h1⟩ := h
  ⟨C, hC, h0, fun e he => hUW (h1 e he)⟩

/-- A set that contains a positive circuit is not empty. -/
theorem ContainsPosCircuit.nonempty (h : M.ContainsPosCircuit U) : U.Nonempty := by
  obtain ⟨C, hC, -, h1⟩ := h
  obtain ⟨e, he⟩ := Function.ne_iff.mp hC.2.1
  exact ⟨e, h1 e he⟩

private theorem sign_aux₁ : ∀ a : SignType, a = 0 ∨ a = 1 → 0 ≤ a := by decide

/-- A set contains a positive circuit if and only if it contains the support of a nonzero vector
without negative elements. -/
theorem containsPosCircuit_iff_vector [Finite E] : M.ContainsPosCircuit U ↔
    ∃ Y ∈ M.vectors, Y ≠ 0 ∧ (∀ e, 0 ≤ Y e) ∧ ∀ e, Y e ≠ 0 → e ∈ U := by
  constructor
  · rintro ⟨C, hC, h0, h1⟩
    exact ⟨C, hC.1, hC.2.1, h0, h1⟩
  · rintro ⟨Y, hY, hY0, h0, h1⟩
    obtain ⟨e, he⟩ := Function.ne_iff.mp hY0
    obtain ⟨C, hC, h2, -⟩ := exists_circuit_conforms hY he
    refine ⟨C, hC, fun f => ?_, fun f hf => h1 f (h2 f hf ▸ hf)⟩
    by_cases hf : C f = 0
    · exact hf.ge
    · exact h2 f hf ▸ h0 f

/-- **The lemma of Farkas for positive circuits** (Lemma 4.5 of arXiv:2607.06172): a set contains a
positive circuit if and only if no covector is `1` on it. -/
theorem containsPosCircuit_iff [Finite E] :
    M.ContainsPosCircuit U ↔ ¬∃ X ∈ M.covectors, ∀ e ∈ U, X e = 1 := by
  rw [containsPosCircuit_iff_vector]
  constructor
  · rintro ⟨Y, hY, hY0, h0, h1⟩ ⟨X, hX, hXU⟩
    obtain ⟨e, he⟩ := Function.ne_iff.mp hY0
    have h2 : ∀ f, 0 ≤ X f * Y f := fun f => by
      by_cases hf : Y f = 0
      · rw [hf, mul_zero]
      · rw [hXU f (h1 f hf), one_mul]
        exact h0 f
    have h3 := (hY X hX).eq_zero_of_nonneg h2 e
    rw [hXU e (h1 e he), one_mul] at h3
    exact he h3
  · contrapose!
    intro h
    obtain ⟨Z, hZ, h1⟩ := exists_mem_eqOn M.zero_mem M.comp_mem (X := 1) U.toFinite fun f hf _ => by
      rcases M.strongElim_covectors.exists_or_exists (σ := 1) (e := f) (P := U) (Z := ∅)
        one_ne_zero (fun _ _ => one_ne_zero) (Set.disjoint_empty _) (Set.notMem_empty f)
        with ⟨X, hX, h1, h2, -⟩ | ⟨Y, hY, h1, h2, h3⟩
      · exact ⟨X, hX, h1, h2⟩
      · have h4 : ∀ g ∉ U, Y g = 0 := fun g hg => h3 g hg (Set.notMem_empty g) fun h => hg (h ▸ hf)
        obtain ⟨g, hg, hgU⟩ := h Y hY (fun h0 => by simp [h0] at h1) fun g => by
          by_cases hg : g ∈ U
          · exact sign_aux₁ _ (h2 g hg)
          · exact (h4 g hg).ge
        exact absurd (h4 g hgU) hg
    exact ⟨Z, hZ, h1⟩

/-! ### Halfspace complexes -/

/-- The sets `U` for which some covector is `σ` at `v` and has values in `P` on `S` and on `U`. -/
def halfspaceComplex (M : OrientedMatroid E) (v : E) (σ : SignType) (P : Set SignType)
    (S : Set E) : Set (Finset E) :=
  {U | ∃ X ∈ M.covectors, X v = σ ∧ (∀ e ∈ S, X e ∈ P) ∧ ∀ e ∈ U, X e ∈ P}

theorem isLowerSet_halfspaceComplex (M : OrientedMatroid E) (v : E) (σ : SignType)
    (P : Set SignType) (S : Set E) : IsLowerSet (M.halfspaceComplex v σ P S) :=
  fun _ _ hba ⟨X, hX, h1, h2, h3⟩ =>
  ⟨X, hX, h1, h2, fun e he => h3 e (hba he)⟩

private theorem sign_aux₄ : ∀ a : SignType, a ≠ 0 → a ≠ -a := by decide

private theorem sign_aux₆ : ∀ a b : SignType, a ≠ -1 → b ≠ -1 → ¬(a ≠ 0 ∧ a = -b) := by decide

private theorem sign_aux₅ : ∀ a b : SignType, a ≠ -1 → b ≠ 1 → a ≠ 0 → b ≠ 0 → a ≠ 0 ∧ a = -b := by
  decide

private theorem sign_aux₂ : ∀ a : SignType, a ≠ 0 → a = 1 ∨ -a = 1 := by decide

section Halfspace

variable {σ : SignType} {P : Set SignType} {S : Set E}

/-- Elimination of an element between the two sides. -/
private theorem halfspace_inter (hσ : σ ≠ 0) (hP : 1 ∈ P) (hP' : -1 ∉ P)
    (he : ∃ X ∈ M.covectors, X e ≠ 0) :
    M.halfspaceComplex v σ P (insert e S) ∩
        {U | ∃ X ∈ M.covectors, X e ≠ 1 ∧ X v = σ ∧ (∀ f ∈ S, X f ∈ P) ∧ ∀ f ∈ U, X f ∈ P} =
      (M.loopContract {e}).halfspaceComplex v σ P S := by
  have hP1 : ∀ {a}, a ∈ P → a ≠ -1 := fun h h' => hP' (h' ▸ h)
  ext U
  constructor
  · rintro ⟨⟨X, hX, hXv, hXS, hXU⟩, ⟨Y, hY, hYe, hYv, hYS, hYU⟩⟩
    have key : ∀ Z ∈ M.covectors, Z e = 0 → Z v = σ → (∀ f ∈ S, Z f ∈ P) → (∀ f ∈ U, Z f ∈ P) →
        U ∈ (M.loopContract {e}).halfspaceComplex v σ P S := fun Z hZ h0 h1 h2 h3 =>
      ⟨Z, ⟨hZ, fun f hf => by rw [Set.mem_singleton_iff.1 hf, h0]⟩, h1, h2, h3⟩
    by_cases h0 : X e = 0
    · exact key X hX h0 hXv (fun f hf => hXS f (Or.inr hf)) hXU
    by_cases h0' : Y e = 0
    · exact key Y hY h0' hYv hYS hYU
    have hsep : e ∈ sep X Y := sign_aux₅ _ _ (hP1 (hXS e (Or.inl rfl))) hYe h0 h0'
    obtain ⟨Z, hZ, hZe, hZf⟩ := M.elim hX hY hsep
    have h1 : ∀ f, X f ∈ P → Y f ∈ P → Z f ∈ P := fun f h1 h2 => by
      rw [hZf f (sign_aux₆ _ _ (hP1 h1) (hP1 h2)), comp_apply]
      split_ifs <;> assumption
    refine key Z hZ hZe ?_ (fun f hf => h1 f (hXS f (Or.inr hf)) (hYS f hf))
      fun f hf => h1 f (hXU f hf) (hYU f hf)
    have h2 : v ∉ sep X Y := fun h => sign_aux₄ _ h.1 (by rw [← hYv] at hXv; exact hXv ▸ h.2)
    rw [hZf v h2, comp_of_ne_zero (hXv ▸ hσ), hXv]
  · rintro ⟨Z, ⟨hZ, hZe⟩, hZv, hZS, hZU⟩
    have hZe := hZe e rfl
    refine ⟨?_, ⟨Z, hZ, by rw [hZe]; decide, hZv, hZS, hZU⟩⟩
    by_cases h0 : (0 : SignType) ∈ P
    · refine ⟨Z, hZ, hZv, ?_, hZU⟩
      rintro f (rfl | hf)
      · rwa [hZe]
      · exact hZS f hf
    · obtain ⟨Y, hY, hYe⟩ : ∃ Y ∈ M.covectors, Y e = 1 := by
        obtain ⟨X, hX, hXe⟩ := he
        rcases sign_aux₂ _ hXe with h | h
        · exact ⟨X, hX, h⟩
        · exact ⟨-X, M.neg_mem hX, h⟩
      have h1 : ∀ f, Z f ∈ P → (Z ∘ₛ Y) f ∈ P := fun f hf => by
        rwa [comp_of_ne_zero fun h => h0 (h ▸ hf)]
      refine ⟨Z ∘ₛ Y, M.comp_mem hZ hY, ?_, ?_, fun f hf => h1 f (hZU f hf)⟩
      · rw [comp_of_ne_zero (hZv ▸ hσ), hZv]
      · rintro f (rfl | hf)
        · rwa [comp_of_eq_zero hZe, hYe]
        · exact h1 f (hZS f hf)

variable [Finite E] [LinearOrder E] {R : Type*} [CommRing R]

omit [Finite E] in
private theorem acyc_empty {n : ℕ} : Acyc R (∅ : Set (Finset E)) n :=
  Leray.acyc_of_card_ne fun _ hs => absurd hs (Set.notMem_empty _)

omit [Finite E] [LinearOrder E] in
private theorem induced_empty {W : Finset E} :
    Leray.induced (∅ : Set (Finset E)) W = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hs => hs.1

private theorem acyc_halfspace_aux (hσ : σ ≠ 0) (hP : 1 ∈ P) (hP' : -1 ∉ P) (r : ℕ) :
    ∀ (M : OrientedMatroid E), M.rank ≤ r → ∀ (W : Finset E) (S : Set E) (n : ℕ), r ≤ n →
      Acyc R (Leray.induced (M.halfspaceComplex v σ P S) W) n := by
  have hzero : ∀ (M : OrientedMatroid E) (S : Set E), (∀ X ∈ M.covectors, X v = 0) →
      M.halfspaceComplex v σ P S = ∅ := fun M S h =>
    Set.eq_empty_of_forall_notMem fun U ⟨X, hX, h1, _⟩ => hσ (h1 ▸ h X hX)
  induction r with
  | zero =>
    intro M hM W S n _
    rw [hzero M S fun X hX => ?_, induced_empty]
    · exact acyc_empty
    · have h1 : M.corank X = 0 := by rw [corank]; omega
      rw [(corank_eq_zero_iff hX).1 h1]
      rfl
  | succ r ihr =>
    intro M hM W
    induction W using Finset.induction_on with
    | empty =>
      intro S n hn
      refine Leray.acyc_of_card_ne fun s hs h => ?_
      rw [Finset.subset_empty.1 hs.2, card_empty] at h
      omega
    | insert e W heW ih =>
      intro S n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hdel : Leray.vertexDeletion (Leray.induced (M.halfspaceComplex v σ P S) (insert e W)) e =
          Leray.induced (M.halfspaceComplex v σ P S) W := by
        rw [Leray.vertexDeletion_induced, erase_insert heW]
      have hlk : Leray.vertexLink (Leray.induced (M.halfspaceComplex v σ P S) (insert e W)) e =
          Leray.induced (M.halfspaceComplex v σ P (insert e S)) W := by
        rw [Leray.vertexLink_induced_insert]
        ext U
        refine and_congr_left fun hU => ⟨?_, ?_⟩
        · rintro ⟨-, X, hX, h1, h2, h3⟩
          refine ⟨X, hX, h1, ?_, fun f hf => h3 f (mem_insert_of_mem hf)⟩
          rintro f (rfl | hf)
          · exact h3 f (mem_insert_self _ _)
          · exact h2 f hf
        · rintro ⟨X, hX, h1, h2, h3⟩
          refine ⟨fun h => heW (hU h), X, hX, h1, fun f hf => h2 f (Or.inr hf), fun f hf => ?_⟩
          rcases mem_insert.1 hf with rfl | hf
          · exact h2 f (Or.inl rfl)
          · exact h3 f hf
      refine Leray.acyc_of_boundsIn (v := e)
        (Leray.isLowerSet_induced (M.isLowerSet_halfspaceComplex v σ P S) _) ?_ ?_
      · rw [hdel]
        exact ih S _ hn
      rw [hdel, hlk]
      by_cases he : ∃ X ∈ M.covectors, X e ≠ 0
      · -- the contraction of `e`
        have hr : (M.loopContract {e}).rank ≤ r := by
          have h1 := M.rank_loopContract {e}
          rw [rk_singleton fun h => ?_] at h1
          · omega
          · obtain ⟨X, hX, hXe⟩ := he
            exact hXe (isLoop_toMatroid_iff.1 h X hX)
        let B : Set (Finset E) :=
          {U | ∃ X ∈ M.covectors, X e ≠ 1 ∧ X v = σ ∧ (∀ f ∈ S, X f ∈ P) ∧ ∀ f ∈ U, X f ∈ P}
        have hB : IsLowerSet B := fun _ _ hba ⟨X, hX, h0, h1, h2, h3⟩ =>
          ⟨X, hX, h0, h1, h2, fun e he => h3 e (hba he)⟩
        have hunion : Leray.induced (M.halfspaceComplex v σ P S) W =
            Leray.induced (M.halfspaceComplex v σ P (insert e S)) W ∪ Leray.induced B W := by
          rw [← Leray.induced_union]
          congr 1
          ext U
          constructor
          · rintro ⟨X, hX, h1, h2, h3⟩
            by_cases h0 : X e = 1
            · refine Or.inl ⟨X, hX, h1, ?_, h3⟩
              rintro f (rfl | hf)
              · rwa [h0]
              · exact h2 f hf
            · exact Or.inr ⟨X, hX, h0, h1, h2, h3⟩
          · rintro (⟨X, hX, h1, h2, h3⟩ | ⟨X, hX, -, h1, h2, h3⟩)
            · exact ⟨X, hX, h1, fun f hf => h2 f (Or.inr hf), h3⟩
            · exact ⟨X, hX, h1, h2, h3⟩
        rw [hunion]
        refine Leray.boundsIn_union
          (Leray.isLowerSet_induced (M.isLowerSet_halfspaceComplex v σ P _) W)
          (Leray.isLowerSet_induced hB W) ?_
        rw [← Leray.induced_inter, halfspace_inter hσ hP hP' he]
        exact ihr _ hr W S m (by omega)
      · -- a loop
        push Not at he
        by_cases h0 : (0 : SignType) ∈ P
        · have : M.halfspaceComplex v σ P (insert e S) = M.halfspaceComplex v σ P S := by
            ext U
            constructor
            · rintro ⟨X, hX, h1, h2, h3⟩
              exact ⟨X, hX, h1, fun f hf => h2 f (Or.inr hf), h3⟩
            · rintro ⟨X, hX, h1, h2, h3⟩
              refine ⟨X, hX, h1, ?_, h3⟩
              rintro f (rfl | hf)
              · rwa [he X hX]
              · exact h2 f hf
          rw [this]
          exact fun z _ _ h => h
        · have : M.halfspaceComplex v σ P (insert e S) = ∅ :=
            Set.eq_empty_of_forall_notMem fun U ⟨X, hX, _, h2, _⟩ =>
              h0 (he X hX ▸ h2 e (Or.inl rfl))
          rw [this, induced_empty]
          exact Leray.Acyc.boundsIn acyc_empty _

/-- **The homology of halfspace complexes.** Let `σ ≠ 0`, and let `P` be a set of signs with `1 ∈ P`
and `-1 ∉ P`. The cycles of the subcomplexes of the halfspace complex induced on finite sets `W`
bound if their faces have at least as many vertices as the rank of the oriented matroid. -/
theorem acyc_induced_halfspaceComplex (M : OrientedMatroid E) (hσ : σ ≠ 0) (hP : 1 ∈ P)
    (hP' : -1 ∉ P) (W : Finset E) {n : ℕ} (hn : M.rank ≤ n) :
    Acyc R (Leray.induced (M.halfspaceComplex v σ P S) W) n :=
  acyc_halfspace_aux hσ hP hP' M.rank M le_rfl W S n hn

end Halfspace

/-! ### The support complex and the element-avoiding complex -/

/-- The **support complex** of an oriented matroid: the finite sets that do not contain a positive
circuit. -/
def supportComplex (M : OrientedMatroid E) : Set (Finset E) := {U | ¬M.ContainsPosCircuit U}

/-- The **element-avoiding complex** of an oriented matroid: the finite sets `U` such that `v₀` is
not in the hull of `U`. -/
def avoidingComplex (M : OrientedMatroid E) (v₀ : E) : Set (Finset E) := {U | v₀ ∉ M.hull U}

theorem isLowerSet_supportComplex (M : OrientedMatroid E) : IsLowerSet M.supportComplex :=
  fun _ _ hba ha h => ha (h.mono hba)

theorem isLowerSet_avoidingComplex (M : OrientedMatroid E) (v₀ : E) :
    IsLowerSet (M.avoidingComplex v₀) :=
  fun _ _ hba ha h => ha (M.hull_mono hba h)

theorem mem_supportComplex_iff [Finite E] {U : Finset E} :
    U ∈ M.supportComplex ↔ ∃ X ∈ M.covectors, ∀ e ∈ U, X e = 1 := by
  rw [supportComplex, Set.mem_ofPred_eq, containsPosCircuit_iff, not_not]
  rfl

private theorem sign_aux₃ : ∀ a : SignType, ¬0 ≤ a ↔ -a = 1 := by decide

theorem mem_avoidingComplex_iff {U : Finset E} :
    U ∈ M.avoidingComplex v₀ ↔ ∃ X ∈ M.covectors, X v₀ = -1 ∧ ∀ e ∈ U, 0 ≤ X e := by
  simp only [avoidingComplex, hull, Set.mem_ofPred_eq, not_forall, exists_prop]
  refine exists_congr fun X => and_congr_right fun _ => ?_
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  rw [sign_aux₃, neg_eq_iff_eq_neg]

variable [Finite E] [LinearOrder E] (R : Type*) [CommRing R]

/-- **The element-avoiding complex is `(d - 1)`-Leray** for an oriented matroid of rank at most `d`:
the reduced homology of the links of all faces vanishes in the degrees at least `d - 1`, with
coefficients in any commutative ring (Corollary 5.14 of arXiv:2607.06172). -/
theorem isPredLeray_avoidingComplex (M : OrientedMatroid E) (v₀ : E) {d : ℕ} (hd : M.rank ≤ d) :
    Leray.IsPredLeray R d (M.avoidingComplex v₀) := by
  have := Fintype.ofFinite E
  intro τ _ m hm
  have h1 : Leray.link (M.avoidingComplex v₀) τ =
      Leray.induced (M.halfspaceComplex v₀ (-1) {a | 0 ≤ a} τ) (univ \ τ) := by
    ext U
    rw [Leray.mem_link, mem_avoidingComplex_iff, Leray.mem_induced, and_comm]
    refine and_congr (exists_congr fun X => and_congr_right fun _ => and_congr_right fun _ => ?_)
      (by simp [subset_sdiff])
    simp only [mem_union, mem_coe, Set.mem_ofPred_eq, or_imp, forall_and]
    exact and_comm
  rw [h1]
  exact acyc_induced_halfspaceComplex M (by decide) (by decide) (by decide) _ (hd.trans hm)

private theorem link_supportComplex [Fintype E] (M : OrientedMatroid E) {τ : Finset E} {v : E}
    (hv : v ∈ τ) : Leray.link M.supportComplex τ =
      Leray.induced (M.halfspaceComplex v 1 {1} τ) (univ \ τ) := by
  ext U
  rw [Leray.mem_link, mem_supportComplex_iff, Leray.mem_induced, and_comm]
  refine and_congr (exists_congr fun X => and_congr_right fun _ => ?_) (by simp [subset_sdiff])
  simp only [mem_union, mem_coe, Set.mem_singleton_iff, or_imp, forall_and]
  exact ⟨fun h => ⟨h.2 v hv, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩

/-- The reduced homology of the induced subcomplexes of the support complex vanishes in all degrees
that are at least the rank. -/
theorem isLeray_supportComplex (M : OrientedMatroid E) {d : ℕ} (hd : M.rank ≤ d) :
    Leray.IsLeray R d M.supportComplex := by
  rw [Leray.isLeray_iff_acyc]
  intro W
  induction W using Finset.induction_on with
  | empty =>
    refine fun n hn => Leray.acyc_of_card_ne fun s hs h => ?_
    rw [Finset.subset_empty.1 hs.2, card_empty] at h
    omega
  | insert e W heW ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Leray.acyc_of_boundsIn (v := e)
      (Leray.isLowerSet_induced M.isLowerSet_supportComplex _) ?_ (Leray.Acyc.boundsIn ?_ _)
    · rw [Leray.vertexDeletion_induced, erase_insert heW]
      exact ih _ hn
    · have := Fintype.ofFinite E
      rw [Leray.vertexLink_induced_insert, Leray.vertexLink_eq_link,
        link_supportComplex M (mem_singleton_self e), Leray.induced_induced]
      exact acyc_induced_halfspaceComplex M (by decide) (by simp) (by simp) _ (by omega)

/-- **The support complex is near-`(d - 1)`-Leray** for an oriented matroid of rank at most `d`: its
reduced homology vanishes in the degrees at least `d`, and that of the links of the nonempty faces
in the degrees at least `d - 1`, with coefficients in any commutative ring (Corollary 5.7 of
arXiv:2607.06172, after Holmsen). -/
theorem isNearPredLeray_supportComplex (M : OrientedMatroid E) {d : ℕ} (hd : M.rank ≤ d) :
    Leray.IsNearPredLeray R d M.supportComplex := by
  have := Fintype.ofFinite E
  refine ⟨fun m hm => ?_, fun τ _ ⟨v, hv⟩ m hm => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    exact (isLeray_supportComplex R M hd).hZero (by omega)
  · rw [link_supportComplex M hv]
    exact acyc_induced_halfspaceComplex M (by decide) (by simp) (by simp) _ (hd.trans hm)

end OrientedMatroid

end TopComb
