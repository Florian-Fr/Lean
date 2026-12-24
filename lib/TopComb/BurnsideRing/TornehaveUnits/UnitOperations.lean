module

public import TopComb.BurnsideRing.NormalFixedPoints
public import TopComb.GCW.Lefschetz.RepresentationUnits
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# Elements of the Burnside ring that come from real representations

Let `G` be a finite group and `x` an element of its Burnside ring `A(G)`.

* `IsRealized x`: there is a finite-dimensional real representation `V` of `G` with
  `φ_H(x) = (-1)^(dim V^H)` for all subgroups `H`, that is `x = e(V) = 1 - [S(V)]`. Products of such
  elements are of this form (`IsRealized.mul`), and also inflated elements
  (`IsRealized.res_quotient`).
* `HasSignMarks x`: all marks of `x` are `1` or `-1`. These are the units of `A(G)`
  (`isUnit_iff_hasSignMarks`).
* `inflatePart N x` is, for a normal subgroup `N`, the element with the marks `φ_{HN}(x)`.
* `card_dvd_sum_mark_sup_zpowers`: for a homomorphism `f` from a finite group `Q` to the normalizer
  of `H`, the sum of the marks of `x` at the subgroups `H⟨f(q)⟩`, `q ∈ Q`, is divisible by `|Q|`.
  For two commuting involutions `a` and `b` which normalize `H`, it gives
  `φ_H(x) = φ_{H⟨a⟩}(x) φ_{H⟨b⟩}(x) φ_{H⟨ab⟩}(x)` for a unit `x` (`mark_eq_mul_of_involutions`).

These are the tools for the theorem of Tornehave on the units of the Burnside ring of a finite
2-group (T. tom Dieck, *Transformation Groups*, IV (2.11), p. 243).
-/

@[expose] public section

noncomputable section

open Module TauCeti Subgroup

universe u

namespace TopComb.TornehaveUnits

open BurnsideRing

/-! ### Realized elements -/

section Realized

variable {G : Type u} [Group G] [Finite G]

/-- The element `x` of `A(G)` comes from a real representation `V` of `G`: all its marks are
`φ_H(x) = (-1)^(dim V^H)`. -/
def IsRealized (x : BurnsideRing G) : Prop :=
  ∃ V : FDRep ℝ G, ∀ H : Subgroup G, mark H x = (-1) ^ finrank ℝ (repFixedSpace V.ρ H)

/-- All marks of `x` are `1` or `-1`. -/
def HasSignMarks (x : BurnsideRing G) : Prop :=
  ∀ H : Subgroup G, mark H x = 1 ∨ mark H x = -1

/-- The units of `A(G)` are the elements whose marks are `1` or `-1`. -/
theorem isUnit_iff_hasSignMarks {x : BurnsideRing G} : IsUnit x ↔ HasSignMarks x := by
  refine ⟨fun h H => Int.isUnit_iff.1 (h.map (mark H)), fun h => ?_⟩
  refine IsUnit.of_mul_eq_one x (ext_mark fun H => ?_)
  rw [map_mul, map_one]
  rcases h H with h | h <;> rw [h] <;> norm_num

/-- An element which comes from a representation `V` is `e(V)`. -/
theorem isRealized_iff_exists_eq {x : BurnsideRing G} :
    IsRealized x ↔ ∃ V : FDRep ℝ G, x = representationUnit V.ρ :=
  exists_congr fun V =>
    ⟨representationUnit_unique V.ρ, fun h H => by rw [h, mark_representationUnit]⟩

/-- A representation on any finite-dimensional real vector space with the right dimensions of
fixed spaces realizes `x`. -/
theorem IsRealized.of_rep {x : BurnsideRing G} {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (h : ∀ H : Subgroup G, mark H x = (-1) ^ finrank ℝ (repFixedSpace ρ H)) : IsRealized x :=
  ⟨FDRep.of ρ, h⟩

/-- `e(V) e(W) = e(V ⊕ W)`. -/
theorem IsRealized.mul {x y : BurnsideRing G} (hx : IsRealized x) (hy : IsRealized y) :
    IsRealized (x * y) := by
  obtain ⟨V, hV⟩ := hx
  obtain ⟨W, hW⟩ := hy
  refine .of_rep (Representation.prod V.ρ W.ρ) fun H => ?_
  rw [map_mul, hV, hW, ← mark_representationUnit, ← mark_representationUnit,
    ← mark_representationUnit, representationUnit_prod, map_mul]

/-- `1 = e(0)`. -/
theorem isRealized_one : IsRealized (1 : BurnsideRing G) :=
  .of_rep (V := PUnit) 1 fun H => by
    rw [map_one, finrank_zero_of_subsingleton, pow_zero]

/-- `-1 = e(ℝ)`. -/
theorem isRealized_neg_one : IsRealized (-1 : BurnsideRing G) :=
  .of_rep (V := ℝ) 1 fun H => by
    have h : repFixedSpace (1 : Representation ℝ G ℝ) H = ⊤ :=
      eq_top_iff.2 fun v _ => (mem_repFixedSpace _).2 fun g _ => rfl
    rw [map_neg, map_one, h, finrank_top, finrank_self, pow_one]

/-- If `-x` comes from a representation, then so does `x`. -/
theorem IsRealized.of_neg {x : BurnsideRing G} (hx : IsRealized (-x)) : IsRealized x := by
  simpa using isRealized_neg_one.mul hx

/-- **Inflation.** If `y ∈ A(G/N)` comes from a representation, then so does its restriction along
`G → G/N`. -/
theorem IsRealized.res_quotient {N : Subgroup G} [N.Normal] {y : BurnsideRing (G ⧸ N)}
    (hy : IsRealized y) : IsRealized (res (QuotientGroup.mk' N) y) := by
  obtain ⟨V, hV⟩ := hy
  refine .of_rep (V.ρ.comp (QuotientGroup.mk' N)) fun H => ?_
  have h : repFixedSpace (V.ρ.comp (QuotientGroup.mk' N) : Representation ℝ G V) H =
      repFixedSpace V.ρ (H.map (QuotientGroup.mk' N)) := by
    ext v
    rw [mem_repFixedSpace, mem_repFixedSpace]
    exact ⟨by rintro h _ ⟨g, hg, rfl⟩; exact h g hg, fun h g hg => h _ ⟨g, hg, rfl⟩⟩
  rw [mark_res, hV, h]

/-- The element of `A(G)` with the marks `φ_{HN}(x)`: the restriction of `x^N ∈ A(G/N)` along
`G → G/N`. -/
def inflatePart (N : Subgroup G) [N.Normal] (x : BurnsideRing G) : BurnsideRing G :=
  res (QuotientGroup.mk' N) (normalFixedHom N x)

/-- The marks of `inflatePart N x` are `φ_{HN}(x)`. -/
theorem mark_inflatePart (N : Subgroup G) [N.Normal] (x : BurnsideRing G) (H : Subgroup G) :
    mark H (inflatePart N x) = mark (H ⊔ N) x := by
  rw [inflatePart, mark_res, mark_normalFixedHom, comap_map_eq, QuotientGroup.ker_mk']

/-- If the elements of `A(G/N)` with marks `1` and `-1` come from representations, then
`inflatePart N x` does so for each `x ∈ A(G)` with marks `1` and `-1`. -/
theorem isRealized_inflatePart (N : Subgroup G) [N.Normal]
    (hN : ∀ y : BurnsideRing (G ⧸ N), HasSignMarks y → IsRealized y) {x : BurnsideRing G}
    (hx : HasSignMarks x) : IsRealized (inflatePart N x) :=
  (hN _ fun L => by rw [mark_normalFixedHom]; exact hx _).res_quotient

/-- **Reduction to units which are trivial above `N`.** Let `N` be a normal subgroup such that the
units of `A(G/N)` come from representations. For a unit `x` the product `y = x · inflatePart N x`
has the marks `φ_H(y) = 1` for `H ≥ N`; if `y` comes from a representation, then so does `x`. -/
theorem isRealized_of_mul_inflatePart {N : Subgroup G} [N.Normal]
    (hN : ∀ y : BurnsideRing (G ⧸ N), HasSignMarks y → IsRealized y) {x : BurnsideRing G}
    (hx : HasSignMarks x)
    (h : ∀ y : BurnsideRing G, HasSignMarks y → (∀ H : Subgroup G, N ≤ H → mark H y = 1) →
      IsRealized y) : IsRealized x := by
  have hsq (H : Subgroup G) : mark H x * mark H x = 1 := by
    rcases hx H with h | h <;> rw [h] <;> norm_num
  have hy : IsRealized (x * inflatePart N x) := by
    refine h _ (fun H => ?_) fun H hH => ?_
    · rw [map_mul, mark_inflatePart]
      rcases hx H with h1 | h1 <;> rcases hx (H ⊔ N) with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · rw [map_mul, mark_inflatePart, sup_eq_left.2 hH, hsq]
  have he : x * inflatePart N x * inflatePart N x = x := ext_mark fun H => by
    rw [map_mul, map_mul, mark_inflatePart, mul_assoc, hsq, mul_one]
  exact he ▸ hy.mul (isRealized_inflatePart N hN hx)

end Realized

/-! ### Congruences -/

section Congruence

variable {G : Type*} [Group G]

/-- The preimage in `NH` of the cyclic subgroup of `WH = NH/H` generated by the class of `n` is
`H⟨n⟩`. -/
theorem weylPreimage_zpowers_mk (H : Subgroup G) (n : normalizer (H : Set G)) :
    weylPreimage H (zpowers (H.normalizerQuotientMk n)) = H ⊔ zpowers (n : G) := by
  refine le_antisymm ?_ (sup_le (le_weylPreimage H _)
    (zpowers_le.2 ⟨n, mem_zpowers (H.normalizerQuotientMk n), rfl⟩))
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 (mem_comap.1 hm)
  have h : (n ^ i)⁻¹ * m ∈ H.normalizerQuotientMk.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hi, inv_mul_cancel]
  have h1 : ((n : G) ^ i)⁻¹ * m ∈ H := (H.normalizerQuotientMk_eq_one_iff _).1 h
  have h2 : (m : G) = (n : G) ^ i * (((n : G) ^ i)⁻¹ * m) := (mul_inv_cancel_left _ _).symm
  change (m : G) ∈ _
  rw [h2]
  exact mul_mem (mem_sup_right (zpow_mem_zpowers _ _)) (mem_sup_left h1)

variable [Finite G]

/-- The marks at `H⟨a⟩` and at `gHg⁻¹⟨gag⁻¹⟩` agree. -/
theorem mark_conj_sup_zpowers (g : G) (H : Subgroup G) (a : G) (x : BurnsideRing G) :
    mark (H.map (MulAut.conj g).toMonoidHom ⊔ zpowers (g * a * g⁻¹)) x =
      mark (H ⊔ zpowers a) x := by
  have h : H.map (MulAut.conj g).toMonoidHom ⊔ zpowers (g * a * g⁻¹) =
      (H ⊔ zpowers a).map (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers]
    rfl
  rw [h]
  exact (DFunLike.congr_fun (mark_eq_of_isConjugate (isConjugate_iff.2 ⟨g, rfl⟩)) x).symm

/-- **Congruences for the marks.** Let `f : Q → G` be a homomorphism from a finite group to a group
`G` with values in the normalizer of the subgroup `H`. Then
`∑_{q ∈ Q} φ_{H⟨f(q)⟩}(x) ≡ 0 mod |Q|` for all `x ∈ A(G)`. -/
theorem card_dvd_sum_mark_sup_zpowers {Q : Type*} [Group Q] [Fintype Q] (H : Subgroup G)
    (f : Q →* G) (hf : ∀ q, f q ∈ normalizer (H : Set G)) (x : BurnsideRing G) :
    (Fintype.card Q : ℤ) ∣ ∑ q, mark (H ⊔ zpowers (f q)) x := by
  let φ : Q →* H.WeylGroup := H.normalizerQuotientMk.comp (f.codRestrict _ hf)
  have h := card_dvd_finsum_mark_zpowers (res φ (fixedPointHom H x))
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h
  refine h.trans (dvd_of_eq (Finset.sum_congr rfl fun q _ => ?_))
  rw [mark_res, mark_fixedPointHom, MonoidHom.map_zpowers]
  exact congrArg (mark · x) (weylPreimage_zpowers_mk H ⟨f q, hf q⟩)

/-- The homomorphism `ℤ/2 → G` with the value `a` at the generator, for `a² = 1`. -/
def homOfInvolution {a : G} (ha : a * a = 1) : Multiplicative (ZMod 2) →* G where
  toFun i := if i = 1 then 1 else a
  map_one' := ite_eq_left rfl
  map_mul' i j := by
    have h : ∀ i j : Multiplicative (ZMod 2), i ≠ 1 → j ≠ 1 → i * j = 1 := by decide
    by_cases hi : i = 1
    · rw [hi, one_mul, ite_eq_left rfl, one_mul]
    · by_cases hj : j = 1
      · rw [hj, mul_one, ite_eq_left rfl, mul_one]
      · rw [ite_eq_left (h i j hi hj), ite_eq_right hi, ite_eq_right hj, ha]

/-- The congruence mod 4 for two commuting elements `a` and `b` of order at most 2 which normalize
`H`. -/
theorem four_dvd_of_involutions (H : Subgroup G) {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (haH : a ∈ normalizer (H : Set G)) (hbH : b ∈ normalizer (H : Set G))
    (x : BurnsideRing G) :
    (4 : ℤ) ∣ mark H x + mark (H ⊔ zpowers a) x + mark (H ⊔ zpowers b) x +
      mark (H ⊔ zpowers (a * b)) x := by
  let f : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* G :=
    (homOfInvolution ha).noncommCoprod (homOfInvolution hb) fun i j => by
      change Commute (if i = 1 then 1 else a) (if j = 1 then 1 else b)
      split_ifs
      · exact Commute.one_left _
      · exact Commute.one_left _
      · exact Commute.one_right _
      · exact hab
  have hf (i j : Multiplicative (ZMod 2)) :
      f (i, j) = (if i = 1 then 1 else a) * (if j = 1 then 1 else b) := rfl
  have h := card_dvd_sum_mark_sup_zpowers H f (fun q => by
    obtain ⟨i, j⟩ := q
    rw [hf]
    split_ifs <;> simp only [one_mul, mul_one, one_mem, haH, hbH, mul_mem haH hbH]) x
  have hs (F : Multiplicative (ZMod 2) → ℤ) : ∑ i, F i = F 1 + F (.ofAdd 1) :=
    Fin.sum_univ_two (fun i : Fin 2 => F (Multiplicative.ofAdd (i : ZMod 2)))
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rw [Fintype.sum_prod_type, hs, hs, hs, hf, hf, hf, hf, ite_eq_left rfl, ite_eq_right hne,
    ite_eq_right hne, ite_eq_left rfl, one_mul, one_mul, mul_one, zpowers_one_eq_bot,
    sup_bot_eq] at h
  refine Eq.mp (congrArg₂ (· ∣ ·) ?_ ?_) h
  · rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]
    norm_num
  · ring

/-- **The product formula.** Let `x ∈ A(G)` have the marks `1` and `-1`, and let `a` and `b` be
commuting elements with `a² = b² = 1` which normalize `H`. Then
`φ_H(x) = φ_{H⟨a⟩}(x) φ_{H⟨b⟩}(x) φ_{H⟨ab⟩}(x)`. -/
theorem mark_eq_mul_of_involutions {x : BurnsideRing G} (hx : HasSignMarks x) (H : Subgroup G)
    {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (haH : a ∈ normalizer (H : Set G)) (hbH : b ∈ normalizer (H : Set G)) :
    mark H x = mark (H ⊔ zpowers a) x * mark (H ⊔ zpowers b) x *
      mark (H ⊔ zpowers (a * b)) x := by
  have h := four_dvd_of_involutions H ha hb hab haH hbH x
  rcases hx H with h1 | h1 <;> rcases hx (H ⊔ zpowers a) with h2 | h2 <;>
    rcases hx (H ⊔ zpowers b) with h3 | h3 <;> rcases hx (H ⊔ zpowers (a * b)) with h4 | h4 <;>
    rw [h1, h2, h3, h4] at h ⊢ <;> revert h <;> decide

end Congruence

end TopComb.TornehaveUnits
