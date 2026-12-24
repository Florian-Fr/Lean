module

public import TopComb.SerreGeneralGroups.BorelLerayHirsch

/-!
# Cohomology in even degrees

Let `π : E → B` be a map of simplicial sets with a chart system and fibre pair `Q`. Suppose that the
structure group acts trivially on `H*(Q; k)`, that `H*(Q; k)` is free of finite rank in every degree
and zero in odd degrees, and that `H*(B; k)` is zero in odd degrees. Then the terms `E₂^{p,q}` are
zero if `p` or `q` is odd and the spectral sequence degenerates
(`TopComb.ChartSystem.degenerates_of_even`).

For a path connected topological group `G`, a `G`-space `F` and an invariant subset `A` this gives:
if `H*(F, A; k)` is free of finite rank in every degree and zero in odd degrees, and `H*(BG; k)` is
zero in odd degrees, the Leray–Serre spectral sequence of `(F_G, A_G) → BG` degenerates, the
restriction to the fibre is surjective, and `H*(F_G, A_G; k)` is a free `H*(BG; k)`-module with a
basis that restricts to a basis of `H*(F, A; k)`
(`TopComb.JoinBorel.degenerates_serreTower_of_even`, `TopComb.JoinBorel.exists_basis_of_even`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Module

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

namespace ChartSystem

variable {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B} {G : Type} {act : G → (Q ⟶ Q)}
  (S : ChartSystem k π act)
include S

/-- If `H^q(Q; k) = 0`, then `E₂^{p,q} = 0`. -/
theorem exists_isRelCobd_of_subsingleton {p q n : ℕ} (hn : p + q = n)
    [Subsingleton ((relCochains k Q).homology q)] (x : filteredCochains k π 1 p n) :
    ∃ y, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π p) (x.1 - y) :=
  S.trivialSystem.exists_of_valueClass_eq_zero hn x fun _ ↦ Subsingleton.elim _ _

variable {ι : ℕ → Type} (β : ∀ q, Basis (ι q) k ((relCochains k Q).homology q))
  (hact : ∀ q, invariants act k q = ⊤)
include β hact

/-- If the structure group acts trivially on `H^q(Q; k)`, this module is free of finite rank and
`H^{p + 1}(B; k) = 0`, then `E₂^{p + 1, q} = 0`. -/
theorem exists_isRelCobd_of_base {p q n : ℕ} [Finite (ι q)] (hn : p + 1 + q = n)
    (hB : ∀ a : B _⦋p + 1⦌ → k, simplexCobd B _ a = 0 → IsRelCobd (⊥ : B.Subcomplex) a)
    (x : filteredCochains k π 2 (p + 1) n) :
    ∃ y, VanishesOn (stageSub π (p + 2)) y ∧ IsRelCobd (stageSub π p) (x.1 - y) := by
  have _ : Fintype (ι q) := Fintype.ofFinite _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
  have hm : p + q = m := by omega
  have ha (i : ι q) := S.isNormalizedCochain_coordinate β hn (toOne one_le_two x) i
  have hb (i : ι q) : ∃ b : B _⦋p⦌ → k, IsNormalizedCochain b ∧
      simplexCobd B p b = S.coordinate β hn (toOne one_le_two x) i := by
    obtain ⟨b, -, hb⟩ := hB _ (S.simplexCobd_coordinate_eq_zero β hn hact x i)
    exact exists_isNormalizedCochain_cobd (ha i) hb
  choose b hb hb' using hb
  obtain ⟨w, hw⟩ := S.trivialSystem.exists_valueClass_eq hm fun σ ↦ ∑ i, b i σ.1 • β q i
  have hwb (i : ι q) : S.coordinate β hm w i = b i := by
    funext σ
    by_cases hσ : σ ∈ B.degenerate p
    · rw [S.isNormalizedCochain_coordinate β hm w i σ hσ, hb i σ hσ]
    · rw [coordinate, ← S.trivialSystem_valueClass, hw ⟨σ, hσ⟩, (β q).repr_sum_self]
  obtain ⟨y, hy, h⟩ := S.trivialSystem.exists_of_valueClass_eq_zero hn
    (toOne one_le_two x - SimplexChart.cobdElt w) fun σ ↦ by
      rw [trivialSystem_valueClass, map_sub, sub_eq_zero]
      refine (β q).ext_elem fun i ↦ ?_
      rw [S.repr_valueClass β hn hact, S.repr_valueClass β hn hact, ← hb' i, ← hwb i,
        S.simplexCobd_coordinate β hm hact]
  refine ⟨y, hy, ?_⟩
  have h₁ : IsRelCobd (stageSub π p) (simplexCobd _ m w.1) := ⟨w.1, w.2.1, rfl⟩
  have h₂ := (h.mono (stageSub_mono (Nat.le_succ p))).add h₁
  have h₃ : (toOne one_le_two x - SimplexChart.cobdElt w).1 - y + simplexCobd _ m w.1 =
      x.1 - y := by
    change x.1 - simplexCobd _ m w.1 - y + simplexCobd _ m w.1 = x.1 - y
    abel
  exact h₃ ▸ h₂

/-- **Cohomology in even degrees.** Let the structure group act trivially on `H*(Q; k)`, let
`H*(Q; k)` be free of finite rank in every degree, and let `H*(Q; k)` and `H*(B; k)` be zero in odd
degrees. Then the spectral sequence degenerates. -/
theorem degenerates_of_even [∀ q, Finite (ι q)]
    (hQ : ∀ q, Odd q → Subsingleton ((relCochains k Q).homology q))
    (hB : ∀ p, Odd p → ∀ a : B _⦋p⦌ → k, simplexCobd B _ a = 0 → IsRelCobd (⊥ : B.Subcomplex) a) :
    (skeletalTower k π).Degenerates := by
  have key (p q n : ℕ) (hn : p + q = n) (hpq : Odd p ∨ Odd q)
      (x : filteredCochains k π 2 p n) :
      ∃ y, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π (p - 1)) (x.1 - y) := by
    rcases hpq with hp | hq
    · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      exact S.exists_isRelCobd_of_base β hact hn (hB _ hp) x
    · have := hQ q hq
      obtain ⟨y, hy, h⟩ := S.exists_isRelCobd_of_subsingleton hn (toOne one_le_two x)
      exact ⟨y, hy, h.mono (stageSub_mono (Nat.sub_le p 1))⟩
  refine degenerates_iff_columnDegenerates.2 fun p ↦
    (columnDegenerates_iff_filteredCochains p).2 fun r n hr x hx ↦ ?_
  rcases lt_or_ge n p with hp | hp
  · refine ⟨x, (eq_zero_of_vanishesOn_stageSub hp hx.1) ▸ fun _ _ ↦ rfl, ?_⟩
    rw [sub_self, map_zero]
    exact fun _ _ ↦ rfl
  obtain ⟨q, hn⟩ := Nat.exists_eq_add_of_le hp
  by_cases hpq : Odd p ∨ Odd q
  · obtain ⟨y, hy, h⟩ := key p q n hn.symm hpq ⟨x, filteredCochains_anti hr hx⟩
    exact ⟨y, hy, by rw [h.simplexCobd_eq_zero]; exact fun _ _ ↦ rfl⟩
  · have hpq' : Even p ∧ Even q := by simpa only [not_or, Nat.not_odd_iff_even] using hpq
    have hn' : Odd (n + 1) := hn ▸ (hpq'.1.add hpq'.2).add_one
    rcases lt_or_ge (n + 1) (p + r) with hr' | hr'
    · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
      rw [sub_zero, eq_zero_of_vanishesOn_stageSub hr' hx.2]
      exact fun _ _ ↦ rfl
    · obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le hr'
      have ho : Odd (p + r) ∨ Odd q' := by
        by_contra hc
        rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hc
        exact Nat.not_even_iff_odd.2 hn' (hq' ▸ hc.1.add hc.2)
      obtain ⟨y, hy, w, hw, h⟩ := key (p + r) q' (n + 1) hq'.symm ho
        ⟨simplexCobd _ n x, simplexCobd_mem_filteredCochains hx 2⟩
      refine ⟨w, hw.mono (stageSub_mono (by omega)), ?_⟩
      rw [map_sub, h, sub_sub_cancel]
      exact hy

end ChartSystem

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (A : SubMulAction G F)

omit [IsTopologicalGroup G] in
/-- A path connected group acts trivially on the cohomology. -/
theorem singularCohomologyMap_smulPairMap_of_pathConnected [PathConnectedSpace G] (g : G) (n : ℕ)
    (u : pairCohomology A k n) : TopPair.singularCohomologyMap (smulPairMap A g) n u = u := by
  have h₁ := map_one (pairRepresentation A k n)
  rw [singularCohomologyMap_smulPairMap_eq_of_joined A
    ((PathConnectedSpace.joined g (1 : G)⁻¹)) n]
  exact LinearMap.congr_fun h₁ u

variable [PathConnectedSpace G] (hfree : ∀ q, Module.Free k (pairCohomology A k q))
  (hfin : ∀ q, Module.Finite k (pairCohomology A k q))
  (hodd : ∀ q, Odd q → Subsingleton (pairCohomology A k q))
  (hBG : ∀ p, Odd p → Subsingleton ((TopCat.of (MilnorJoin.Base G)).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) p))
include hfree hfin hodd hBG

/-- **Cohomology in even degrees.** Let `G` be path connected, let `H*(F, A; k)` be free of finite
rank in every degree, and let `H*(F, A; k)` and `H*(BG; k)` be zero in odd degrees. Then the
Leray–Serre spectral sequence of `(F_G, A_G) → BG` degenerates. -/
theorem degenerates_serreTower_of_even : (serreTower A k).Degenerates := by
  refine (chartSystem A k).degenerates_of_even
    (fun q ↦ Module.Free.chooseBasis k (pairCohomology A k q)) (fun q ↦ ?_) hodd fun p hp a ha ↦ ?_
  · exact eq_top_iff.2 fun u _ g ↦ singularCohomologyMap_smulPairMap_of_pathConnected A g q u
  · obtain ⟨u, hu⟩ := exists_isClassOfValues (Y := TopCat.of (MilnorJoin.Base G)) ha
    have := hBG p hp
    exact hu.isRelCobd (Subsingleton.elim _ _)

/-- Under the assumptions of `TopComb.JoinBorel.degenerates_serreTower_of_even`, the restriction to
the fibre is surjective. -/
theorem surjective_fiberAt_of_even (e : MilnorJoin G) (q : ℕ) :
    Function.Surjective (TopPair.singularCohomologyMap (R := kk) (k := k) (M := kk)
      (fiberAt A e) q) :=
  (surjective_fiberAt_iff_degenerates A hfree hfin e).2
    ⟨fun q u g ↦ singularCohomologyMap_smulPairMap_of_pathConnected A g q u,
      degenerates_serreTower_of_even A hfree hfin hodd hBG⟩ q

/-- Under the assumptions of `TopComb.JoinBorel.degenerates_serreTower_of_even`, `H*(F_G, A_G; k)`
is a free `H*(BG; k)`-module, with a basis that restricts to a basis of `H*(F, A; k)`. -/
theorem exists_basis_of_even [Nontrivial k] (e : MilnorJoin G) :
    letI := SerrePages.pairPullbackModule (K := k) (P := pair A)
      (Y := TopCat.of (MilnorJoin.Base G)) (projHom G F)
    ∃ (c : ∀ q, Fin (finrank k (pairCohomology A k q)) → PairCohomology.Group k (pair A) q)
      (b : Basis (Σ q, Fin (finrank k (pairCohomology A k q)))
        (CohomologyRing k (TopCat.of (MilnorJoin.Base G))) (PairCohomology.Total k (pair A))),
      (∀ s, b s = PairCohomology.of s.1 (c s.1 s.2)) ∧
        ∀ q, ∃ β : Basis (Fin (finrank k (pairCohomology A k q))) k (pairCohomology A k q),
          ∀ i, β i = TopPair.singularCohomologyMap (fiberAt A e) q (c q i) :=
  exists_basis_of_surjective_fiberAt A hfree hfin e
    (surjective_fiberAt_of_even A hfree hfin hodd hBG e)

end JoinBorel

end TopComb
