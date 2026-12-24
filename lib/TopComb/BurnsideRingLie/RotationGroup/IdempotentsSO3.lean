module

public import TopComb.BurnsideRingLie.RotationGroup.OrbitMarksSO3
public import TopComb.BurnsideRingLie.RotationGroup.IdempotentValuesSO3
public import TopComb.BurnsideRingLie.Components
public import TopComb.GroupTheory.RotationGroup.PerfectSubgroups

/-!
# The idempotents of the Burnside ring of `SO(3)`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(5.11), Exercise 4 (p. 260). Let
`G = SO(3)` and let `I`, `O`, `T` be the icosahedral, the octahedral and the tetrahedral group.

* `idempotentX`: `x = G/I - G/T - G/D₅ - G/D₃`; `mark_idempotentX`: its mark is `1` at `I` and `0`
  at the other groups;
* `idempotentY`: `y = G/O(2) + G/O - G/D₄ - G/D₃`; `mark_idempotentY`: its mark is `0` at `I` and
  `G`, and `1` at the other groups;
* `isIdempotentElem_iff`: the idempotents of `A(G)` are `0`, `1`, `x`, `y`, `x + y`, `1 - x`,
  `1 - y`, `1 - x - y`; `card_isIdempotentElem`: these are eight elements;
* `mem_perfectSubgroups_SO3_iff`, `ncard_perfectClasses_SO3`: there are three conjugacy classes of
  perfect closed subgroups, those of `1`, `I` and `G`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Pointwise

namespace TopComb.RotationGroup

open WeylSubgroup LieBurnsideRing

/-- The element `x = G/I - G/T - G/D₅ - G/D₃` of `A(SO(3))`. -/
def idempotentX : LieBurnsideRing SO3 :=
  orbit WeylSubgroup.icosahedral.space - orbit WeylSubgroup.tetrahedral.space -
    orbit (WeylSubgroup.dihedral 5 (by norm_num)).space -
    orbit (WeylSubgroup.dihedral 3 (by norm_num)).space

/-- The element `y = G/O(2) + G/O - G/D₄ - G/D₃` of `A(SO(3))`. -/
def idempotentY : LieBurnsideRing SO3 :=
  orbit WeylSubgroup.circleNormalizer.space + orbit WeylSubgroup.octahedral.space -
    orbit (WeylSubgroup.dihedral 4 (by norm_num)).space -
    orbit (WeylSubgroup.dihedral 3 (by norm_num)).space

/-- The function on the list with the value `1` at the icosahedral group and `0` elsewhere. -/
def valuesX : WeylSubgroup → ℤ
  | .icosahedral => 1
  | _ => 0

/-- The function on the list with the value `0` at `SO(3)` and at the icosahedral group and `1`
elsewhere. -/
def valuesY : WeylSubgroup → ℤ
  | .icosahedral => 0
  | .all => 0
  | _ => 1

/-- **The marks of `x`**: `1` at the icosahedral group and `0` at the other groups. -/
theorem mark_idempotentX (t : WeylSubgroup) : mark t.space idempotentX = valuesX t := by
  rw [idempotentX, map_sub, map_sub, map_sub, mark_orbit_icosahedral, mark_orbit_tetrahedral,
    mark_orbit_dihedral _ (by lia), mark_orbit_dihedral _ (by lia)]
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  iterate 6 rfl
  simp only [marksIcosahedral, marksTetrahedral, marksDihedral, valuesX]
  split_ifs <;> lia

/-- **The marks of `y`**: `0` at `SO(3)` and at the icosahedral group and `1` at the other
groups. -/
theorem mark_idempotentY (t : WeylSubgroup) : mark t.space idempotentY = valuesY t := by
  rw [idempotentY, map_sub, map_sub, map_add, mark_orbit_circleNormalizer, mark_orbit_octahedral,
    mark_orbit_dihedral _ (by lia), mark_orbit_dihedral _ (by lia)]
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  iterate 6 rfl
  simp only [marksCircleNormalizer, marksOctahedral, marksDihedral, valuesY]
  split_ifs <;> lia

/-- The element `a y + b x + c (1 - x - y)` of `A(SO(3))`. -/
def combination (a b c : ℤ) : LieBurnsideRing SO3 :=
  (a : LieBurnsideRing SO3) * idempotentY + (b : LieBurnsideRing SO3) * idempotentX +
    (c : LieBurnsideRing SO3) * (1 - idempotentX - idempotentY)

/-- The marks of `a y + b x + c (1 - x - y)`: `c` at `SO(3)`, `b` at the icosahedral group and `a`
at the other groups. -/
theorem mark_combination (a b c : ℤ) (t : WeylSubgroup) : mark t.space (combination a b c) =
    a * valuesY t + b * valuesX t + c * (1 - valuesX t - valuesY t) := by
  simp only [combination, map_add, map_mul, map_sub, map_one, map_intCast, mark_idempotentX,
    mark_idempotentY, Int.cast_id]

lemma mark_all_combination (a b c : ℤ) :
    mark WeylSubgroup.all.space (combination a b c) = c := by
  rw [mark_combination]
  change a * 0 + b * 0 + c * (1 - 0 - 0) = c
  ring

lemma mark_icosahedral_combination (a b c : ℤ) :
    mark WeylSubgroup.icosahedral.space (combination a b c) = b := by
  rw [mark_combination]
  change a * 0 + b * 1 + c * (1 - 1 - 0) = b
  ring

lemma mark_combination_of_ne (a b c : ℤ) {t : WeylSubgroup} (h1 : t ≠ .all)
    (h2 : t ≠ .icosahedral) : mark t.space (combination a b c) = a := by
  rw [mark_combination]
  have hv : valuesX t = 0 ∧ valuesY t = 1 := by
    cases t
    exacts [absurd rfl h1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, absurd rfl h2, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl⟩]
  rw [hv.1, hv.2]
  ring

/-- An element of `A(SO(3))` with the mark `c` at `SO(3)`, the mark `b` at the icosahedral group and
the mark `a` at the other groups is `a y + b x + c (1 - x - y)`. -/
lemma eq_combination {z : LieBurnsideRing SO3} {a b c : ℤ}
    (h1 : ∀ t : WeylSubgroup, t ≠ .all → t ≠ .icosahedral → mark t.space z = a)
    (h2 : mark WeylSubgroup.icosahedral.space z = b) (h3 : mark WeylSubgroup.all.space z = c) :
    z = combination a b c := by
  refine ext_mark_space fun t => ?_
  by_cases ht : t = .all
  · rw [ht, h3, mark_all_combination]
  by_cases ht' : t = .icosahedral
  · rw [ht', h2, mark_icosahedral_combination]
  rw [h1 t ht ht', mark_combination_of_ne _ _ _ ht ht']

/-- **The element `1 - x - y`** has the mark `1` at `SO(3)` and the mark `0` at the other groups. -/
theorem mark_one_sub_idempotentX_sub_idempotentY :
    mark WeylSubgroup.all.space (1 - idempotentX - idempotentY) = 1 ∧
      ∀ t : WeylSubgroup, t ≠ .all → mark t.space (1 - idempotentX - idempotentY) = 0 := by
  have h (t : WeylSubgroup) : mark t.space (1 - idempotentX - idempotentY) =
      1 - valuesX t - valuesY t := by
    rw [map_sub, map_sub, map_one, mark_idempotentX, mark_idempotentY]
  refine ⟨h .all, fun t ht => (h t).trans ?_⟩
  cases t
  exacts [absurd rfl ht, rfl, rfl, rfl, rfl, rfl, rfl]

/-- The element `x` is idempotent. -/
theorem isIdempotentElem_idempotentX : IsIdempotentElem idempotentX :=
  ext_mark_space fun t => by
    rw [map_mul, mark_idempotentX]
    cases t <;> rfl

/-- The element `y` is idempotent. -/
theorem isIdempotentElem_idempotentY : IsIdempotentElem idempotentY :=
  ext_mark_space fun t => by
    rw [map_mul, mark_idempotentY]
    cases t <;> rfl

/-- The idempotents `x` and `y` are orthogonal. -/
theorem idempotentX_mul_idempotentY : idempotentX * idempotentY = 0 :=
  ext_mark_space fun t => by
    rw [map_mul, mark_idempotentX, mark_idempotentY, map_zero]
    cases t <;> rfl

/-- **The idempotents of `A(SO(3))`** (tom Dieck, *Transformation Groups*, Exercise 4 of IV.(5.11)
(p. 260)) are `0`, `1`, `x`, `y`, `x + y`, `1 - x`, `1 - y` and `1 - x - y`. -/
theorem isIdempotentElem_iff {e : LieBurnsideRing SO3} : IsIdempotentElem e ↔
    e = 0 ∨ e = 1 ∨ e = idempotentX ∨ e = idempotentY ∨ e = idempotentX + idempotentY ∨
      e = 1 - idempotentX ∨ e = 1 - idempotentY ∨ e = 1 - idempotentX - idempotentY := by
  have hX := isIdempotentElem_idempotentX
  have hY := isIdempotentElem_idempotentY
  have hXY := hX.add hY (by rw [idempotentX_mul_idempotentY, mul_comm,
    idempotentX_mul_idempotentY, add_zero])
  constructor
  · intro he
    have h := eq_combination (fun t h1 h2 => mark_eq_of_isIdempotentElem he h1 h2)
      (rfl : mark WeylSubgroup.icosahedral.space e = _) (rfl : mark WeylSubgroup.all.space e = _)
    rcases mark_eq_zero_or_one he WeylSubgroup.circleNormalizer.space with h1 | h1 <;>
    rcases mark_eq_zero_or_one he WeylSubgroup.icosahedral.space with h2 | h2 <;>
    rcases mark_eq_zero_or_one he WeylSubgroup.all.space with h3 | h3 <;>
    rw [h1, h2, h3] at h <;>
    simp only [combination, Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero] at h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans (by ring))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans (by ring)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans (by ring))))))
    · exact Or.inr (Or.inl (h.trans (by ring)))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact .zero
    · exact .one
    · exact hX
    · exact hY
    · exact hXY
    · exact hX.one_sub
    · exact hY.one_sub
    · rw [sub_sub]
      exact hXY.one_sub

/-- **There are `2³` idempotents in `A(SO(3))`.** -/
theorem card_isIdempotentElem :
    Nat.card {e : LieBurnsideRing SO3 // IsIdempotentElem e} = 2 ^ 3 := by
  have h01 (i : Fin 2) : (i.1 : ℤ) = 0 ∨ (i.1 : ℤ) = 1 := by
    have := i.2
    lia
  have hex {n : ℤ} (h : n = 0 ∨ n = 1) : ∃ i : Fin 2, (i.1 : ℤ) = n :=
    h.elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩
  let f (p : Fin 2 × Fin 2 × Fin 2) : {e : LieBurnsideRing SO3 // IsIdempotentElem e} :=
    ⟨combination p.1.1 p.2.1.1 p.2.2.1, ext_mark_space fun t => by
      rw [map_mul]
      refine IsIdempotentElem.iff_eq_zero_or_one.mpr ?_
      by_cases ht : t = .all
      · rw [ht, mark_all_combination]
        exact h01 _
      by_cases ht' : t = .icosahedral
      · rw [ht', mark_icosahedral_combination]
        exact h01 _
      rw [mark_combination_of_ne _ _ _ ht ht']
      exact h01 _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      have h0 := congrArg Subtype.val h
      have h1 := congrArg (mark WeylSubgroup.circleNormalizer.space) h0
      have h2 := congrArg (mark WeylSubgroup.icosahedral.space) h0
      have h3 := congrArg (mark WeylSubgroup.all.space) h0
      change mark _ (combination _ _ _) = mark _ (combination _ _ _) at h1 h2 h3
      rw [mark_combination_of_ne _ _ _ (by simp) (by simp),
        mark_combination_of_ne _ _ _ (by simp) (by simp)] at h1
      rw [mark_icosahedral_combination, mark_icosahedral_combination] at h2
      rw [mark_all_combination, mark_all_combination] at h3
      exact Prod.ext (Fin.ext (by exact_mod_cast h1))
        (Prod.ext (Fin.ext (by exact_mod_cast h2)) (Fin.ext (by exact_mod_cast h3)))
    · rintro ⟨e, he⟩
      obtain ⟨i, hi⟩ := hex (mark_eq_zero_or_one he WeylSubgroup.circleNormalizer.space)
      obtain ⟨j, hj⟩ := hex (mark_eq_zero_or_one he WeylSubgroup.icosahedral.space)
      obtain ⟨k, hk⟩ := hex (mark_eq_zero_or_one he WeylSubgroup.all.space)
      exact ⟨(i, j, k), Subtype.ext (eq_combination
        (fun t h1 h2 => (mark_eq_of_isIdempotentElem he h1 h2).trans hi.symm) hj.symm hk.symm).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod, Nat.card_fin]
  norm_num

/-! ### Perfect subgroups -/

/-- **The perfect closed subgroups of `SO(3)`** (those which are the closure of their commutator
subgroup) are the trivial group, the conjugates of the icosahedral group and `SO(3)`. -/
theorem mem_perfectSubgroups_SO3_iff {H : SubgroupSpace SO3} :
    H ∈ perfectSubgroups SO3 ↔ H.toSubgroup = ⊥ ∨
      (∃ g : SO3, MulAut.conj g • H.toSubgroup = icosahedralRotations) ∨ H.toSubgroup = ⊤ := by
  constructor
  · intro h
    by_cases hs : Group.IsSolvable H.toSubgroup
    · have h1 := mem_perfectSubgroups_iff_solvableResidual_eq.mp h
      rw [(solvableResidual_eq_bot_iff H).mpr hs] at h1
      exact Or.inl (h1 ▸ rfl)
    · exact Or.inr (exists_conj_icosahedral_or_eq_top H.isClosed hs)
  · intro h
    have h1 : Group.IsPerfect H.toSubgroup := (isPerfect_iff_exists_conj H.isClosed).mpr h
    rw [mem_perfectSubgroups_iff]
    change ⁅H.toSubgroup, H.toSubgroup⁆.topologicalClosure = H.toSubgroup
    rw [Subgroup.commutator_eq_self]
    exact le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl H.isClosed)
      (Subgroup.le_topologicalClosure _)

/-- The classes of the perfect closed subgroups of `SO(3)` are those of the trivial group, of the
icosahedral group and of `SO(3)`. -/
theorem perfectClasses_SO3 : perfectClasses SO3 =
    {.mk (.trivialSubgroup SO3), .mk WeylSubgroup.icosahedral.space, .mk ⊤} := by
  ext c
  constructor
  · rintro ⟨H, hH, rfl⟩
    rcases mem_perfectSubgroups_SO3_iff.mp hH with h | ⟨g, h⟩ | h
    · exact Or.inl (congrArg _ (SubgroupSpace.toSubgroup_injective h))
    · exact Or.inr (Or.inl (mk_eq_mk_of_conj h))
    · exact Or.inr (Or.inr (congrArg _ (SubgroupSpace.toSubgroup_injective h)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, mem_perfectSubgroups_SO3_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨_, mem_perfectSubgroups_SO3_iff.mpr
        (Or.inr (Or.inl ⟨1, by rw [map_one, one_smul]; rfl⟩)), rfl⟩
    · exact ⟨_, mem_perfectSubgroups_SO3_iff.mpr (Or.inr (Or.inr rfl)), rfl⟩

/-- **`SO(3)` has three conjugacy classes of perfect closed subgroups.** -/
theorem ncard_perfectClasses_SO3 : (perfectClasses SO3).ncard = 3 := by
  have key {H K : SubgroupSpace SO3} (h : SubgroupClassSpace.mk H = .mk K) :
      Nat.card H.toSubgroup = Nat.card K.toSubgroup := by
    obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.mp h
    rw [← hg]
    exact card_conj_smul g K.toSubgroup
  have h1 : Nat.card (SubgroupSpace.trivialSubgroup SO3).toSubgroup = 1 := Subgroup.card_bot
  have h2 : Nat.card WeylSubgroup.icosahedral.space.toSubgroup = 60 := card_icosahedralRotations
  have h3 : Nat.card (⊤ : SubgroupSpace SO3).toSubgroup = 0 := by
    have := infinite_top
    exact Nat.card_eq_zero_of_infinite (α := (⊤ : Subgroup SO3))
  rw [perfectClasses_SO3, ncard_eq_three]
  refine ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩
  · exact absurd (h1.symm.trans ((key h).trans h2)) (by norm_num)
  · exact absurd (h1.symm.trans ((key h).trans h3)) (by norm_num)
  · exact absurd (h2.symm.trans ((key h).trans h3)) (by norm_num)

end TopComb.RotationGroup
