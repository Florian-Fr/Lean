module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TopComb.HomPlus.FactorElimination

/-!
# Cocycles for arcs, and the cohomology of `Hom` of a forest of paths

Let `S` be a proper subset of the vertices of the cycle `C_m`. The graph `C_m[S]` is a disjoint
union of paths, and those with at least two vertices are the arcs of `S`. This file determines the
cohomology of `Hom(C_m[S], K_W)` with explicit cocycles, for a finite linearly ordered set `W` with
at least three elements and with coefficients in an arbitrary abelian group.

* `JoinComplex.patternCochain`: the function on the cells `η` with support `S` whose value is
  constant on the cells with prescribed `η v` for `v ∈ Q` and with one-element sets `η v` for `v ∈ S
  ∖ Q`.
* `JoinComplex.arcCochain L S ω Q`: the cochain `σ_Q^S`, for which the prescribed sets are
  `W ∖ {ω}`.
* `JoinComplex.HasArcBasis`: the classes of the cochains `σ_Q^S`, for `Q` in a family of subsets of
  `S`, form a basis of the cohomology. `JoinComplex.HasArcBasis.insert_one` and
  `JoinComplex.HasArcBasis.insert_sphere` describe the effect of an additional factor.
* `JoinComplex.cyclePlus m W`: the complex `Hom₊(C_m, K_W)`; `JoinComplex.leftEnds S`: the first
  vertices of the arcs of `S`.
* `JoinComplex.hasArcBasis_cyclePlus`: for `S ≠ V(C_m)` the classes of `σ_Q^S`, for the sets `Q` of
  left ends of arcs, form a basis of the cohomology of the functions on the cells with support `S`,
  that is, by `JoinComplex.entryMap`, of the cohomology of `Hom(C_m[S], K_W)`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsections 20.3.1 and 20.3.2,
  pp. 356–357.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

universe u

section Pattern

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]
  {L L' K : JoinComplex V W} {S Q : Finset V} {φ : V → Finset W} {η : V → Finset W} {v : V}

/-! ### Cochains given by a pattern -/

/-- The condition that `η` has the values `φ u` for `u ∈ Q` and values with one element for the
other elements of `S`. -/
def IsPattern (S Q : Finset V) (φ : V → Finset W) (η : V → Finset W) : Prop :=
  (∀ u ∈ Q, η u = φ u) ∧ ∀ u ∈ S, u ∉ Q → #(η u) = 1

variable (L S Q φ) in
open scoped Classical in
/-- The function with the value `x` on all cells of `L` with support `S` that have the values `φ u`
for `u ∈ Q` and values with one element for the other elements of `S`. -/
def patternCochain : M →+ ((V → Finset W) → M) where
  toFun x := cut L S fun η => if IsPattern S Q φ η then x else 0
  map_zero' := by
    refine (congrArg _ (funext fun η => ?_)).trans (map_zero (cut L S))
    simp
  map_add' x y := by
    refine Eq.trans (congrArg _ (funext fun η => ?_)) (map_add (cut L S) _ _)
    dsimp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]

omit [LinearOrder W] in
theorem supported_patternCochain (x : M) : Supported L S (patternCochain L S Q φ x) :=
  supported_cut _

omit [LinearOrder W] in
open scoped Classical in
theorem patternCochain_apply (x : M) (h : η ∈ L) (hS : supp η = S) :
    patternCochain L S Q φ x η = if IsPattern S Q φ η then x else 0 :=
  cut_of_mem h hS fun η => if IsPattern S Q φ η then x else 0

omit [LinearOrder W] in
theorem patternCochain_of_pattern (x : M) (h : η ∈ L) (hS : supp η = S) (hP : IsPattern S Q φ η) :
    patternCochain L S Q φ x η = x := (patternCochain_apply x h hS).trans (ite_eq_left hP)

omit [LinearOrder W] in
theorem patternCochain_of_not (x : M) (hP : ¬ IsPattern S Q φ η) :
    patternCochain L S Q φ x η = 0 := by
  by_cases h : η ∈ L ∧ supp η = S
  · exact (patternCochain_apply x h.1 h.2).trans (ite_eq_right hP)
  · exact supported_patternCochain x η h

omit [LinearOrder W] in
theorem patternCochain_congr_complex (h : ∀ η, supp η = S → (η ∈ L ↔ η ∈ L')) (x : M) :
    patternCochain L S Q φ x = patternCochain L' S Q φ x := by
  funext η
  by_cases hP : IsPattern S Q φ η
  · by_cases hη : η ∈ L ∧ supp η = S
    · rw [patternCochain_of_pattern x hη.1 hη.2 hP,
        patternCochain_of_pattern x ((h η hη.2).1 hη.1) hη.2 hP]
    · rw [supported_patternCochain x η hη,
        supported_patternCochain x η fun h' => hη ⟨(h η h'.2).2 h'.1, h'.2⟩]
  · rw [patternCochain_of_not x hP, patternCochain_of_not x hP]

/-- The number of vertices before the factor `v`, for the cells of a pattern. -/
def patternBefore (S Q : Finset V) (φ : V → Finset W) (v : V) : ℕ :=
  ∑ u with u < v, if u ∈ Q then #(φ u) else if u ∈ S then 1 else 0

omit [LinearOrder W] in
theorem sizeBefore_of_isPattern (h : IsPattern S Q φ η) (hS : supp η ⊆ S) :
    sizeBefore η v = patternBefore S Q φ v := by
  refine sum_congr rfl fun u _ => ?_
  split_ifs with h₁ h₂
  · rw [h.1 u h₁]
  · exact h.2 u h₂ h₁
  · rw [card_eq_zero, ← not_nonempty_iff_eq_empty, ← mem_supp]
    exact fun h => h₂ (hS h)

omit [LinearOrder W] [Fintype V] in
theorem isPattern_clear (hv : v ∈ S) (hQ : Q ⊆ S.erase v) (h1 : #(η v) = 1) :
    IsPattern (S.erase v) Q φ (clear η v) ↔ IsPattern S Q φ η := by
  have hvQ : v ∉ Q := fun h => ne_of_mem_erase (hQ h) rfl
  constructor
  · refine fun h => ⟨fun u hu => ?_, fun u hu huQ => ?_⟩
    · rw [← h.1 u hu, clear_of_ne (ne_of_mem_of_not_mem hu hvQ)]
    · rcases eq_or_ne u v with rfl | hne
      · exact h1
      · rw [← h.2 u (mem_erase.2 ⟨hne, hu⟩) huQ, clear_of_ne hne]
  · refine fun h => ⟨fun u hu => ?_, fun u hu huQ => ?_⟩
    · rw [← h.1 u hu, clear_of_ne (ne_of_mem_of_not_mem hu hvQ)]
    · rw [clear_of_ne (ne_of_mem_erase hu), h.2 u (mem_of_mem_erase hu) huQ]

omit [LinearOrder W] [Fintype V] in
theorem isPattern_clear_insert (hQ : Q ⊆ S.erase v) (h1 : η v = φ v) :
    IsPattern (S.erase v) Q φ (clear η v) ↔ IsPattern S (insert v Q) φ η := by
  have hvQ : v ∉ Q := fun h => ne_of_mem_erase (hQ h) rfl
  constructor
  · refine fun h => ⟨fun u hu => ?_, fun u hu huQ => ?_⟩
    · rcases mem_insert.1 hu with rfl | hu
      · exact h1
      · rw [← h.1 u hu, clear_of_ne (ne_of_mem_of_not_mem hu hvQ)]
    · rw [mem_insert, not_or] at huQ
      rw [← h.2 u (mem_erase.2 ⟨huQ.1, hu⟩) huQ.2, clear_of_ne huQ.1]
  · refine fun h => ⟨fun u hu => ?_, fun u hu huQ => ?_⟩
    · rw [← h.1 u (mem_insert_of_mem hu), clear_of_ne (ne_of_mem_of_not_mem hu hvQ)]
    · rw [clear_of_ne (ne_of_mem_erase hu), h.2 u (mem_of_mem_erase hu)]
      rw [mem_insert, not_or]
      exact ⟨ne_of_mem_erase hu, huQ⟩

omit [LinearOrder W] in
theorem sizeBefore_clear_eq (η : V → Finset W) (v : V) :
    sizeBefore (clear η v) v = sizeBefore η v :=
  sum_congr rfl fun u hu => by rw [clear_of_ne (mem_filter.1 hu).2.ne]

omit [LinearOrder W] in
/-- The insertion of a factor with one element in the cochain of a pattern. -/
theorem insertAt_one_patternCochain (hv : v ∈ S) (hQ : Q ⊆ S.erase v)
    (hL : ∀ η ∈ L, supp η = S → clear η v ∈ L') (x : M) :
    insertAt L S v (#· = 1) 1 (patternCochain L' (S.erase v) Q φ x) =
      (-1 : ℤ) ^ patternBefore (S.erase v) Q φ v • patternCochain L S Q φ x := by
  funext η
  rw [Pi.smul_apply]
  by_cases h : η ∈ L ∧ supp η = S
  swap
  · rw [supported_insertAt _ _ _ η h, supported_patternCochain x η h, smul_zero]
  have hcs : supp (clear η v) = S.erase v := by rw [supp_clear, h.2]
  by_cases h1 : #(η v) = 1
  · rw [insertAt_apply _ h.1 h.2 h1]
    by_cases hP : IsPattern S Q φ η
    · have hP' := (isPattern_clear hv hQ h1).2 hP
      rw [patternCochain_of_pattern x (hL η h.1 h.2) hcs hP',
        patternCochain_of_pattern x h.1 h.2 hP, one_mul, ← sizeBefore_clear_eq,
        sizeBefore_of_isPattern hP' hcs.le]
    · rw [patternCochain_of_not x hP, patternCochain_of_not x fun h' =>
        hP ((isPattern_clear hv hQ h1).1 h'), smul_zero, smul_zero]
  · rw [insertAt_of_not (P := (#· = 1)) _ h1, patternCochain_of_not x fun h' =>
      h1 (h'.2 v hv fun h => ne_of_mem_erase (hQ h) rfl), smul_zero]

omit [LinearOrder W] in
/-- The insertion of a factor with a fixed value in the cochain of a pattern. -/
theorem insertAt_eq_patternCochain {e : ℕ} (hQ : Q ⊆ S.erase v)
    (hL : ∀ η ∈ L, supp η = S → clear η v ∈ L') (x : M) :
    insertAt L S v (· = φ v) e (patternCochain L' (S.erase v) Q φ x) =
      (-1 : ℤ) ^ (e * patternBefore (S.erase v) Q φ v) •
        patternCochain L S (insert v Q) φ x := by
  funext η
  rw [Pi.smul_apply]
  by_cases h : η ∈ L ∧ supp η = S
  swap
  · rw [supported_insertAt _ _ _ η h, supported_patternCochain x η h, smul_zero]
  have hcs : supp (clear η v) = S.erase v := by rw [supp_clear, h.2]
  by_cases h1 : η v = φ v
  · rw [insertAt_apply (P := (· = φ v)) _ h.1 h.2 h1]
    by_cases hP : IsPattern S (insert v Q) φ η
    · have hP' := (isPattern_clear_insert hQ h1).2 hP
      rw [patternCochain_of_pattern x (hL η h.1 h.2) hcs hP',
        patternCochain_of_pattern x h.1 h.2 hP, ← sizeBefore_clear_eq,
        sizeBefore_of_isPattern hP' hcs.le]
    · rw [patternCochain_of_not x hP, patternCochain_of_not x fun h' =>
        hP ((isPattern_clear_insert hQ h1).1 h'), smul_zero, smul_zero]
  · rw [insertAt_of_not (P := (· = φ v)) _ h1, patternCochain_of_not x fun h' =>
      h1 (h'.1 v (mem_insert_self _ _)), smul_zero]

end Pattern

/-! ### Bases of the cohomology -/

section Basis

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] [Fintype W] {M : Type*}
  [AddCommGroup M] {L L' K : JoinComplex V W} {S : Finset V} {v : V} {ω : W}

variable (L S ω) in
/-- **The cochain `σ_V^S`** with the coefficient `x`: its value is `x` on the cells `η` with support
`S` such that `η v = W ∖ {ω}` for `v ∈ V` and `η v` has one element for `v ∈ S ∖ V`, and `0` on the
other cells. -/
def arcCochain (Q : Finset V) : M →+ ((V → Finset W) → M) :=
  patternCochain L S Q fun _ => univ.erase ω

theorem supported_arcCochain (Q : Finset V) (x : M) : Supported L S (arcCochain L S ω Q x) :=
  supported_cut _

variable (M L S ω) in
/-- The classes of the cochains `σ_V^S`, for `V` in a set `𝒬` of subsets of `S`, form a basis of the
cohomology of the functions on the cells of `L` with support `S`, for coefficients in `M`: every
cocycle is cohomologous to a sum `∑_V σ_V^S(c_V)`, and the coefficients `c_V` are determined by the
class. -/
def HasArcBasis (𝒬 : Finset (Finset V)) : Prop :=
  (∀ f : (V → Finset W) → M, Supported L S f → suppCob L S f = 0 →
    ∃ (c : Finset V → M) (g : (V → Finset W) → M), Supported L S g ∧
      f = ∑ Q ∈ 𝒬, arcCochain L S ω Q (c Q) + suppCob L S g) ∧
  ∀ (c : Finset V → M) (g : (V → Finset W) → M), Supported L S g →
    ∑ Q ∈ 𝒬, arcCochain L S ω Q (c Q) = suppCob L S g → ∀ Q ∈ 𝒬, c Q = 0

theorem HasArcBasis.congr {𝒬 : Finset (Finset V)} (h : ∀ η, supp η = S → (η ∈ L ↔ η ∈ L'))
    (hL : HasArcBasis M L S ω 𝒬) : HasArcBasis M L' S ω 𝒬 := by
  have h' : ∀ η, supp η = S → (η ∈ L' ↔ η ∈ L) := fun η hη => (h η hη).symm
  have ha : ∀ Q (x : M), arcCochain L' S ω Q x = arcCochain L S ω Q x := fun Q x =>
    patternCochain_congr_complex h' x
  constructor
  · intro f hf hd
    obtain ⟨c, g, hg, h₁⟩ := hL.1 f (hf.congr h') (by rwa [suppCob_congr h])
    refine ⟨c, g, hg.congr h, ?_⟩
    simp only [ha]
    rw [h₁, suppCob_congr h]
  · intro c g hg hd
    simp only [ha] at hd
    exact hL.2 c g (hg.congr h') (by rw [hd, suppCob_congr h])

/-- The empty support: there is one cell. -/
theorem hasArcBasis_empty (h : (fun _ => ∅) ∈ L) : HasArcBasis M L ∅ ω {∅} := by
  have h₀ : supp (fun _ : V => (∅ : Finset W)) = ∅ := supp_eq_empty_iff.2 rfl
  have ha : ∀ x : M, arcCochain L ∅ ω ∅ x (fun _ => ∅) = x := fun x =>
    patternCochain_of_pattern x h h₀ ⟨fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩
  have hs : ∀ g : (V → Finset W) → M, suppCob L ∅ g (fun _ => ∅) = 0 := fun g => by
    rw [suppCob_apply h h₀]
    simp
  constructor
  · refine fun f hf hd => ⟨fun _ => f fun _ => ∅, 0, supported_zero, ?_⟩
    rw [sum_singleton, map_zero, add_zero]
    funext η
    by_cases hη : supp η = ∅
    · obtain rfl := supp_eq_empty_iff.1 hη
      rw [ha]
    · rw [hf η fun h => hη h.2, supported_arcCochain _ _ η fun h => hη h.2]
  · intro c g _ hd Q hQ
    rw [mem_singleton.1 hQ, ← ha (c ∅), ← sum_singleton (fun Q => arcCochain L ∅ ω Q (c Q)) ∅, hd,
      hs]

/-- **A factor with a simplex as fibre** does not change the basis. -/
theorem HasArcBasis.insert_one {𝒬 : Finset (Finset V)} (hv : v ∈ S) (hflag : FlagAt L S v)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ S.erase v) (h : HasArcBasis M (L.extendable v) (S.erase v) ω 𝒬) :
    HasArcBasis M L S ω 𝒬 := by
  let b : Finset V → ℕ := fun Q => patternBefore (S.erase v) Q (fun _ => univ.erase ω) v
  have hi : ∀ Q ∈ 𝒬, ∀ x : M, insertAt L S v (#· = 1) 1
      (arcCochain (L.extendable v) (S.erase v) ω Q x) = arcCochain L S ω Q ((-1 : ℤ) ^ b Q • x) :=
    fun Q hQ x => by
      rw [map_zsmul]
      exact insertAt_one_patternCochain hv (h𝒬 Q hQ) (hL_extendable hv) x
  constructor
  · intro f hf hd
    obtain ⟨z, g, hz, hg, h₁⟩ := exists_eq_insertAt_add hv hflag ω hf hd
    have hdz : suppCob (L.extendable v) (S.erase v) z = 0 := by
      refine insertAt_injective hv (supported_suppCob z) ?_
      rw [h₁, map_add, suppCob_suppCob hg, add_zero,
        suppCob_insertAt_one hv (hL_extendable hv) hz, neg_eq_zero] at hd
      exact hd
    obtain ⟨c, g', hg', h₂⟩ := h.1 z hz hdz
    refine ⟨fun Q => (-1 : ℤ) ^ b Q • c Q, g - insertAt L S v (#· = 1) 1 g',
      hg.sub (supported_insertAt _ _ _), ?_⟩
    rw [map_sub, suppCob_insertAt_one hv (hL_extendable hv) hg', h₁, h₂, map_add, map_sum,
      sum_congr rfl fun Q hQ => hi Q hQ (c Q)]
    abel
  · intro c g hg hd Q hQ
    have h₁ : insertAt L S v (#· = 1) 1 (∑ Q ∈ 𝒬, arcCochain (L.extendable v) (S.erase v) ω Q
        ((-1 : ℤ) ^ b Q • c Q)) = suppCob L S g := by
      rw [map_sum, ← hd]
      exact sum_congr rfl fun Q hQ => by rw [hi Q hQ, neg_one_pow_smul_self]
    obtain ⟨z', hz', h₂⟩ := exists_eq_suppCob_of_insertAt hv hflag ω
      (supported_sum fun Q _ => supported_arcCochain Q _) hg h₁
    have := h.2 _ z' hz' h₂ Q hQ
    rw [← neg_one_pow_smul_self (b Q) (c Q), this, smul_zero]

/-- **An isolated factor with the boundary of a simplex as fibre** doubles the basis. -/
theorem HasArcBasis.insert_sphere {𝒬 : Finset (Finset V)} (hv : v ∈ S) (hK : SphereAt L K S v)
    (hW : 3 ≤ Fintype.card W) (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ S.erase v) (h : HasArcBasis M K (S.erase v) ω 𝒬) :
    HasArcBasis M L S ω (𝒬 ∪ 𝒬.image (insert v)) := by
  let b : Finset V → ℕ := fun Q => patternBefore (S.erase v) Q (fun _ => univ.erase ω) v
  let n := Fintype.card W - 1
  have hvQ : ∀ Q ∈ 𝒬, v ∉ Q := fun Q hQ h => ne_of_mem_erase (h𝒬 Q hQ h) rfl
  have hi : ∀ Q ∈ 𝒬, ∀ x : M, insertAt L S v (#· = 1) 1
      (arcCochain K (S.erase v) ω Q x) = arcCochain L S ω Q ((-1 : ℤ) ^ b Q • x) :=
    fun Q hQ x => by
      rw [map_zsmul]
      exact insertAt_one_patternCochain hv (h𝒬 Q hQ) (fun η => hK.clear_mem) x
  have hi' : ∀ Q ∈ 𝒬, ∀ x : M, insertAt L S v (· = univ.erase ω) n
      (arcCochain K (S.erase v) ω Q x) =
        arcCochain L S ω (insert v Q) ((-1 : ℤ) ^ (n * b Q) • x) :=
    fun Q hQ x => by
      rw [map_zsmul]
      exact insertAt_eq_patternCochain (φ := fun _ => univ.erase ω) (h𝒬 Q hQ)
        (fun η => hK.clear_mem) x
  have hdisj : Disjoint 𝒬 (𝒬.image (insert v)) := by
    rw [disjoint_left]
    intro Q hQ hQ'
    obtain ⟨Q', -, rfl⟩ := mem_image.1 hQ'
    exact hvQ _ hQ (mem_insert_self _ _)
  have hinj : Set.InjOn (insert v) (𝒬 : Set (Finset V)) := fun Q hQ Q' hQ' h => by
    rw [← erase_insert (hvQ Q hQ), h, erase_insert (hvQ Q' hQ')]
  have hsum : ∀ c : Finset V → M, ∑ Q ∈ 𝒬 ∪ 𝒬.image (insert v), arcCochain L S ω Q (c Q) =
      ∑ Q ∈ 𝒬, arcCochain L S ω Q (c Q) +
        ∑ Q ∈ 𝒬, arcCochain L S ω (insert v Q) (c (insert v Q)) := fun c => by
    rw [sum_union hdisj, sum_image hinj]
  constructor
  · intro f hf hd
    obtain ⟨z₀, z₁, g, hz₀, hz₁, hg, h₁⟩ := exists_eq_insertAt_add_insertAt ω hv hK hW hf hd
    have hdz : suppCob K (S.erase v) z₀ = 0 ∧ suppCob K (S.erase v) z₁ = 0 := by
      rw [h₁, map_add, map_add, suppCob_suppCob hg, add_zero,
        suppCob_insertAt_one hv (fun η => hK.clear_mem) hz₀, suppCob_insertAt_top hv hK hW hz₁,
        ← map_neg, ← map_zsmul] at hd
      obtain ⟨h₂, h₃⟩ := insertAt_add_insertAt_injective hv hK hW (supported_suppCob z₀).neg
        ((supported_suppCob z₁).zsmul _) hd
      exact ⟨neg_eq_zero.1 h₂, by rw [← neg_one_pow_smul_self n (suppCob K (S.erase v) z₁), h₃,
        smul_zero]⟩
    obtain ⟨c₀, g₀, hg₀, h₂⟩ := h.1 z₀ hz₀ hdz.1
    obtain ⟨c₁, g₁, hg₁, h₃⟩ := h.1 z₁ hz₁ hdz.2
    let c : Finset V → M := fun Q => if v ∈ Q then (-1 : ℤ) ^ (n * b (Q.erase v)) • c₁ (Q.erase v)
      else (-1 : ℤ) ^ b Q • c₀ Q
    refine ⟨c, g - insertAt L S v (#· = 1) 1 g₀ + (-1 : ℤ) ^ n •
      insertAt L S v (· = univ.erase ω) n g₁, (hg.sub (supported_insertAt _ _ _)).add
        ((supported_insertAt _ _ _).zsmul _), ?_⟩
    have hc₀ : ∀ Q ∈ 𝒬, c Q = (-1 : ℤ) ^ b Q • c₀ Q := fun Q hQ => ite_eq_right (hvQ Q hQ)
    have hc₁ : ∀ Q ∈ 𝒬, c (insert v Q) = (-1 : ℤ) ^ (n * b Q) • c₁ Q := fun Q hQ => by
      rw [← erase_insert (hvQ Q hQ)]
      exact ite_eq_left (by simp) |>.trans (by simp [hvQ Q hQ])
    rw [hsum, map_add, map_sub, map_zsmul, suppCob_insertAt_one hv (fun η => hK.clear_mem) hg₀,
      suppCob_insertAt_top hv hK hW hg₁, neg_one_pow_smul_self, h₁, h₂, h₃, map_add, map_add,
      map_sum, map_sum, sum_congr rfl fun Q hQ => hi Q hQ (c₀ Q),
      sum_congr rfl fun Q hQ => hi' Q hQ (c₁ Q),
      sum_congr rfl fun Q hQ => congrArg (arcCochain L S ω Q) (hc₀ Q hQ),
      sum_congr rfl fun Q hQ => congrArg (arcCochain L S ω (insert v Q)) (hc₁ Q hQ)]
    abel
  · intro c g hg hd
    have h₁ : insertAt L S v (#· = 1) 1 (∑ Q ∈ 𝒬, arcCochain K (S.erase v) ω Q
        ((-1 : ℤ) ^ b Q • c Q)) + insertAt L S v (· = univ.erase ω) n
          (∑ Q ∈ 𝒬, arcCochain K (S.erase v) ω Q ((-1 : ℤ) ^ (n * b Q) • c (insert v Q))) =
            suppCob L S g := by
      rw [map_sum, map_sum, ← hd, hsum]
      congr 1
      · exact sum_congr rfl fun Q hQ => by rw [hi Q hQ, neg_one_pow_smul_self]
      · exact sum_congr rfl fun Q hQ => by rw [hi' Q hQ, neg_one_pow_smul_self]
    obtain ⟨z₀, z₁, hz₀, hz₁, h₂, h₃⟩ := exists_eq_suppCob_of_insertAt_add hv hK hW
      (supported_sum fun Q _ => supported_arcCochain Q _)
      (supported_sum fun Q _ => supported_arcCochain Q _) hg h₁
    intro Q hQ
    rcases mem_union.1 hQ with hQ | hQ
    · have := h.2 _ z₀ hz₀ h₂ Q hQ
      rw [← neg_one_pow_smul_self (b Q) (c Q), this, smul_zero]
    · obtain ⟨Q, hQ', rfl⟩ := mem_image.1 hQ
      have := h.2 _ z₁ hz₁ h₃ Q hQ'
      rw [← neg_one_pow_smul_self (n * b Q) (c (insert v Q)), this, smul_zero]

end Basis

/-! ### The cycle -/

section Cycle

variable {m : ℕ} [NeZero m] {W : Type} [LinearOrder W] [Fintype W] {M : Type*} [AddCommGroup M]
  {S : Finset (Fin m)} {ω : W}

/-- Two vertices of the cycle `C_m` are adjacent if and only if one is the successor of the other.
-/
theorem cycleGraph_adj_iff (hm : 2 ≤ m) {u v : Fin m} :
    (SimpleGraph.cycleGraph m).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  exact or_comm

variable (m W) in
/-- The complex `Hom₊(C_m, K_W)`, where `K_W` is the complete graph with the vertices `W`. -/
abbrev cyclePlus : JoinComplex (Fin m) W :=
  homPlusCells (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph W).Adj

omit [LinearOrder W] [Fintype W] in
theorem mem_cyclePlus (hm : 2 ≤ m) {η : Fin m → Finset W} :
    η ∈ cyclePlus m W ↔ ∀ v, Disjoint (η v) (η (v + 1)) := by
  rw [mem_homPlusCells]
  simp only [cycleGraph_adj_iff hm, SimpleGraph.top_adj]
  constructor
  · intro h v
    rw [disjoint_left]
    exact fun w hw hw' => h v (v + 1) (Or.inl rfl) w hw w hw' rfl
  · rintro h a b (rfl | rfl) u hu w hw rfl
    · exact disjoint_left.1 (h a) hu hw
    · exact disjoint_left.1 (h b) hw hu

/-- **The left ends of the arcs** of a set `S` of vertices of the cycle: the `v ∈ S` with `v - 1 ∉
S` and `v + 1 ∈ S`. If `S` is not the set of all vertices, they correspond to the connected
components of `C_m[S]` with at least two vertices. -/
def leftEnds (S : Finset (Fin m)) : Finset (Fin m) := {v ∈ S | v - 1 ∉ S ∧ v + 1 ∈ S}

theorem mem_leftEnds {v : Fin m} : v ∈ leftEnds S ↔ v ∈ S ∧ v - 1 ∉ S ∧ v + 1 ∈ S := mem_filter

theorem leftEnds_subset (S : Finset (Fin m)) : leftEnds S ⊆ S := filter_subset _ _

/-- A nonempty set of vertices that contains with `v` the vertex `v + 1` is the set of all vertices.
-/
theorem eq_univ_of_add_one_mem (hS : S.Nonempty) (h : ∀ v ∈ S, v + 1 ∈ S) : S = univ := by
  obtain ⟨v, hv⟩ := hS
  have key : ∀ (k : ℕ) (u : Fin m), (u - v).val = k → u ∈ S := fun k => by
    induction k with
    | zero =>
      intro u hu
      rwa [sub_eq_zero.1 (Fin.ext hu : u - v = 0)]
    | succ k ih =>
      intro u hu
      have h0 : u - v ≠ 0 := fun h => by simp [h] at hu
      have := h (u - 1) (ih _ (by
        rw [sub_right_comm, Fin.val_sub_one_of_ne_zero h0, hu, Nat.add_sub_cancel]))
      rwa [sub_add_cancel] at this
  exact eq_univ_of_forall fun u => key _ u rfl

theorem fin_one_ne_zero (hm : 2 ≤ m) : (1 : Fin m) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  exact one_ne_zero

theorem fin_one_add_one_ne_zero (hm : 3 ≤ m) : (1 + 1 : Fin m) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [Ne, Fin.ext_iff, Fin.val_add]
  simp only [Fin.val_one, Fin.val_zero, Nat.reduceAdd]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [LinearOrder W] [Fintype W] in
/-- A cell with an empty factor `v` can be extended by a vertex that does not lie in the factors
before and after `v`. -/
theorem update_mem_cyclePlus (hm : 2 ≤ m) {θ : Fin m → Finset W} {v : Fin m} {w : W}
    (hθ : θ ∈ cyclePlus m W) (h₁ : w ∉ θ (v - 1)) (h₂ : w ∉ θ (v + 1)) :
    Function.update θ v {w} ∈ cyclePlus m W := by
  rw [mem_cyclePlus hm] at hθ ⊢
  intro x
  have hne : ∀ y : Fin m, y + 1 ≠ y := fun y h => fin_one_ne_zero hm (add_eq_left.1 h)
  rcases eq_or_ne x v with rfl | hx
  · rw [Function.update_self, Function.update_of_ne (hne x), disjoint_singleton_left]
    exact h₂
  · rw [Function.update_of_ne hx]
    rcases eq_or_ne (x + 1) v with rfl | hx'
    · rw [Function.update_self, disjoint_singleton_right]
      rwa [add_sub_cancel_right] at h₁
    · rw [Function.update_of_ne hx']
      exact hθ x

omit [LinearOrder W] [Fintype W] in
theorem flagAt_cyclePlus (hm : 2 ≤ m) {v : Fin m} (hv : v ∈ S) : FlagAt (cyclePlus m W) S v := by
  intro η hη h
  have hne : ∀ y : Fin m, y + 1 ≠ y := fun y h => fin_one_ne_zero hm (add_eq_left.1 h)
  rw [mem_cyclePlus hm]
  intro x
  rcases eq_or_ne x v with rfl | hx
  · rw [disjoint_left]
    intro w hw
    have := (mem_cyclePlus hm).1 (h w hw) x
    rwa [Function.update_self, Function.update_of_ne (hne x), clear_of_ne (hne x),
      disjoint_singleton_left] at this
  · rcases eq_or_ne (x + 1) v with rfl | hx'
    · rw [disjoint_right]
      intro w hw
      have := (mem_cyclePlus hm).1 (h w hw) x
      rwa [Function.update_self, Function.update_of_ne hx, clear_of_ne hx,
        disjoint_singleton_right] at this
    · obtain ⟨w, hw⟩ := mem_supp.1 (hη ▸ hv : v ∈ supp η)
      have := (mem_cyclePlus hm).1 (h w hw) x
      rwa [Function.update_of_ne hx, Function.update_of_ne hx', clear_of_ne hx,
        clear_of_ne hx'] at this

variable (M ω) in
/-- **The cohomology of `Hom(C_m[S], K_W)` for a proper subset `S`**: the classes of the cochains
`σ_V^S`, for the sets `V` of left ends of arcs of `S`, form a basis. -/
theorem hasArcBasis_cyclePlus (hm : 3 ≤ m) (hW : 3 ≤ Fintype.card W) (hS : S ≠ univ) :
    HasArcBasis M (cyclePlus m W) S ω (leftEnds S).powerset := by
  have hm2 : 2 ≤ m := by omega
  have hne : ∀ y : Fin m, y + 1 ≠ y := fun y h => fin_one_ne_zero hm2 (add_eq_left.1 h)
  have hne' : ∀ y : Fin m, y - 1 ≠ y := fun y h => hne (y - 1) (by rw [sub_add_cancel, h])
  have hne2 : ∀ y : Fin m, y - 1 - 1 ≠ y := fun y h => fin_one_add_one_ne_zero hm (by
    rwa [sub_sub, sub_eq_self] at h)
  have hne3 : ∀ y : Fin m, y + 1 ≠ y - 1 := fun y h => hne2 (y + 1) (by
    rw [add_sub_cancel_right, h])
  have hempty : ∀ {T : Finset (Fin m)} {θ : Fin m → Finset W} {x : Fin m}, supp θ = T → x ∉ T →
      θ x = ∅ := fun hθ hx => by rwa [← not_nonempty_iff_eq_empty, ← mem_supp, hθ]
  suffices h : ∀ (n : ℕ) (S : Finset (Fin m)), #S = n → S ≠ univ →
      HasArcBasis M (cyclePlus m W) S ω (leftEnds S).powerset from h _ S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hS
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have : leftEnds (∅ : Finset (Fin m)) = ∅ := subset_empty.1 (leftEnds_subset _)
    rw [this, powerset_empty]
    exact hasArcBasis_empty empty_mem_homPlusCells
  obtain ⟨v, hv, hv1⟩ : ∃ v ∈ S, v + 1 ∉ S := by
    by_contra h
    push Not at h
    exact hS (eq_univ_of_add_one_mem hSne h)
  have herase : S.erase v ≠ univ := fun h => notMem_erase v S (h ▸ mem_univ v)
  have hcard : #(S.erase v) < n := hn ▸ card_erase_lt_of_mem hv
  have hflag := flagAt_cyclePlus (W := W) hm2 hv
  have hv1' : v + 1 ∉ S.erase v := fun h => hv1 (mem_of_mem_erase h)
  by_cases h : v - 1 ∈ S ∧ v - 1 - 1 ∉ S
  · -- the arc `{v - 1, v}`
    set u := v - 1 with hu
    have huS : u ∈ S.erase v := mem_erase.2 ⟨hne' v, h.1⟩
    have herase' : (S.erase v).erase u ≠ univ := fun h => notMem_erase u _ (h ▸ mem_univ u)
    have hcard' : #((S.erase v).erase u) < n := (card_erase_lt_of_mem huS).trans hcard
    have hsphere : SphereAt ((cyclePlus m W).extendable v) (cyclePlus m W) (S.erase v) u := by
      intro η hη
      have hη1 : η (v + 1) = ∅ := hempty hη hv1'
      have hηv : η v = ∅ := hempty hη (notMem_erase v S)
      have hη2 : η (u - 1) = ∅ := hempty hη fun h' => h.2 (mem_of_mem_erase h')
      constructor
      · rintro ⟨w, hw⟩
        constructor
        · refine (cyclePlus m W).lower ((clear_le η u).trans fun x => ?_) hw
          rcases eq_or_ne x v with rfl | hx
          · rw [hηv]
            exact empty_subset _
          · rw [Function.update_of_ne hx]
        · intro hu'
          have := (mem_cyclePlus hm2).1 hw u
          rw [sub_add_cancel, Function.update_self, Function.update_of_ne (hne' v), hu',
            disjoint_singleton_right] at this
          exact this (mem_univ w)
      · rintro ⟨hη', hu'⟩
        obtain ⟨w, hw⟩ : ∃ w, w ∉ η u := by
          by_contra h'
          push Not at h'
          exact hu' (eq_univ_of_forall h')
        refine ⟨w, update_mem_cyclePlus hm2 ?_ hw (by rw [hη1]; exact notMem_empty w)⟩
        rw [mem_cyclePlus hm2] at hη' ⊢
        intro x
        rcases eq_or_ne x u with rfl | hx
        · rw [sub_add_cancel, hηv]
          exact disjoint_empty_right _
        · rcases eq_or_ne (x + 1) u with hx' | hx'
          · rw [← hx', add_sub_cancel_right] at hη2
            rw [hη2]
            exact disjoint_empty_left _
          · have := hη' x
            rwa [clear_of_ne hx, clear_of_ne hx'] at this
    have hl : leftEnds S = insert u (leftEnds ((S.erase v).erase u)) := by
      ext x
      simp only [mem_insert, mem_leftEnds, mem_erase]
      rcases eq_or_ne x u with rfl | hxu
      · simp only [true_or, iff_true]
        exact ⟨h.1, h.2, by rwa [sub_add_cancel]⟩
      rcases eq_or_ne x v with rfl | hxv
      · simp only [hxu, false_or, ne_eq, not_true_eq_false, false_and, and_false, iff_false]
        exact fun h' => h'.2.1 h.1
      have h₁ : x + 1 ≠ v := fun h' => hxu (by rw [hu, ← h', add_sub_cancel_right])
      by_cases h₂ : x = v + 1
      · subst h₂
        simp [hv1, hxu]
      have h₃ : x - 1 ≠ v := fun h' => h₂ (by rw [← h', sub_add_cancel])
      by_cases h₄ : x = u - 1
      · subst h₄
        simp [h.2, hxu]
      have h₅ : x + 1 ≠ u := fun h' => h₄ (by rw [← h', add_sub_cancel_right])
      have h₆ : x - 1 ≠ u := fun h' => hxv (by rw [← sub_add_cancel x 1, h', hu, sub_add_cancel])
      simp [hxu, hxv, h₁, h₃, h₅, h₆]
    have hsub : ∀ Q ∈ (leftEnds ((S.erase v).erase u)).powerset, Q ⊆ (S.erase v).erase u :=
      fun Q hQ => (mem_powerset.1 hQ).trans (leftEnds_subset _)
    rw [hl, powerset_insert]
    refine HasArcBasis.insert_one hv hflag (fun Q hQ => ?_)
      (HasArcBasis.insert_sphere huS hsphere hW hsub (ih _ hcard' _ rfl herase'))
    rcases mem_union.1 hQ with hQ | hQ
    · exact (hsub Q hQ).trans (erase_subset _ _)
    · obtain ⟨Q, hQ', rfl⟩ := mem_image.1 hQ
      exact insert_subset huS ((hsub Q hQ').trans (erase_subset _ _))
  · -- an isolated vertex, or the last vertex of an arc with more than two vertices
    have hext : ∀ θ : Fin m → Finset W, supp θ = S.erase v →
        (θ ∈ cyclePlus m W ↔ θ ∈ (cyclePlus m W).extendable v) := by
      intro θ hθ
      have hθ1 : θ (v + 1) = ∅ := hempty hθ hv1'
      have hθv : θ v = ∅ := hempty hθ (notMem_erase v S)
      constructor
      · intro hθL
        obtain ⟨w, hw⟩ : ∃ w, w ∉ θ (v - 1) := by
          by_cases h1 : v - 1 ∈ S
          · have h2 : v - 1 - 1 ∈ supp θ := by
              rw [hθ]
              exact mem_erase.2 ⟨hne2 v, by_contra fun h' => h ⟨h1, h'⟩⟩
            obtain ⟨w, hw⟩ := mem_supp.1 h2
            have := (mem_cyclePlus hm2).1 hθL (v - 1 - 1)
            rw [sub_add_cancel] at this
            exact ⟨w, disjoint_left.1 this hw⟩
          · exact ⟨ω, by rw [hempty hθ fun h' => h1 (mem_of_mem_erase h')]; exact notMem_empty ω⟩
        exact ⟨w, update_mem_cyclePlus hm2 hθL hw (by rw [hθ1]; exact notMem_empty w)⟩
      · rintro ⟨w, hw⟩
        refine (cyclePlus m W).lower (fun x => ?_) hw
        rcases eq_or_ne x v with rfl | hx
        · rw [hθv]
          exact empty_subset _
        · rw [Function.update_of_ne hx]
    have hl : leftEnds S = leftEnds (S.erase v) := by
      ext x
      simp only [mem_leftEnds, mem_erase]
      rcases eq_or_ne x v with rfl | hxv
      · simp [hv1]
      by_cases h₂ : x = v + 1
      · subst h₂
        simp [hv1]
      have h₃ : x - 1 ≠ v := fun h' => h₂ (by rw [← h', sub_add_cancel])
      by_cases h₄ : x = v - 1
      · subst h₄
        simp only [sub_add_cancel, ne_eq, not_true_eq_false, false_and, and_false, iff_false]
        exact fun h' => h ⟨h'.1, h'.2.1⟩
      have h₅ : x + 1 ≠ v := fun h' => h₄ (by rw [← h', add_sub_cancel_right])
      simp [hxv, h₃, h₅]
    rw [hl]
    exact HasArcBasis.insert_one hv hflag
      (fun Q hQ => (mem_powerset.1 hQ).trans (leftEnds_subset _))
      ((ih _ hcard _ rfl herase).congr hext)

end Cycle

end TopComb.JoinComplex
