module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max

/-!
# The size of a laminar family

A family of sets is *laminar* when any two of its members are nested or disjoint. A laminar family
of nonempty subsets of a set with `n ≥ 1` elements has at most `2 * n - 1` members: the family is
a forest ordered by inclusion, whose leaves are at most the `n` elements and whose branching nodes
have at least two children. This is the form for nonempty sets of the classical bound on laminar
families (see Korte and Vygen, *Combinatorial Optimization: Theory and Algorithms*, and Schrijver,
*Combinatorial Optimization: Polyhedra and Efficiency*).

The proof is by strong induction on the size of the ground set. Take a member of the family other
than the ground set itself, of the largest size: it is maximal for inclusion. Every member of the
family is inside it, disjoint from it, or the ground set, so the family splits into the members
inside it, a laminar family on the maximal member, and the members disjoint from it, a laminar
family on the rest of the ground set.

## Main results

* `Finset.card_add_one_le_two_mul_card_of_laminar` — a laminar family of nonempty subsets of a
  nonempty finite set `U` has at most `2 * #U - 1` members.
* `Finset.card_add_one_le_two_mul_card_of_laminar_nonvacuous` — the hypotheses hold together with
  equality, at the two singletons and the whole of a set of two elements.
-/

@[expose] public section

namespace Finset

variable {α : Type*}

/-- The bound on a laminar family of nonempty subsets of any finite set, in truncated subtraction:
at most `2 * #U - 1` members, so none on the empty set. -/
private theorem card_le_two_mul_card_sub_one_of_laminar :
    ∀ (n : ℕ) (U : Finset α) (F : Finset (Finset α)), U.card = n →
      (∀ A ∈ F, A.Nonempty ∧ A ⊆ U) →
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
      F.card ≤ 2 * U.card - 1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U F hn hsub hlam
    by_cases hF : (F.erase U).Nonempty
    · obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (F.erase U) Finset.card hF
      obtain ⟨hMU, hMF⟩ := Finset.mem_erase.mp hM
      obtain ⟨hMne, hMsub⟩ := hsub M hMF
      have hMlt : M.card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hMsub, hMU⟩)
      -- the members inside `M` and the members disjoint from `M`
      have hin : (F.filter (· ⊆ M)).card ≤ 2 * M.card - 1 :=
        ih M.card (hn ▸ hMlt) M _ rfl
          (fun A hA => by
            obtain ⟨hAF, hAM⟩ := Finset.mem_filter.mp hA
            exact ⟨(hsub A hAF).1, hAM⟩)
          (fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      have hout : (F.filter (Disjoint · M)).card ≤ 2 * (U \ M).card - 1 :=
        ih (U \ M).card (by
          have := Finset.card_sdiff_of_subset hMsub
          have := hMne.card_pos
          omega) (U \ M) _ rfl
          (fun A hA => by
            obtain ⟨hAF, hAM⟩ := Finset.mem_filter.mp hA
            exact ⟨(hsub A hAF).1, fun a ha =>
              Finset.mem_sdiff.mpr ⟨(hsub A hAF).2 ha, Finset.disjoint_left.mp hAM ha⟩⟩)
          (fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      have hcover : F ⊆ (F.filter (· ⊆ M) ∪ F.filter (Disjoint · M)) ∪ {U} := by
        intro A hA
        by_cases hAU : A = U
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hAU)
        · refine Finset.mem_union_left _ ?_
          have hAe : A ∈ F.erase U := Finset.mem_erase.mpr ⟨hAU, hA⟩
          rcases hlam A hA M hMF with h | h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h⟩)
          · have : M = A := Finset.eq_of_subset_of_card_le h (hmax A hAe)
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, this ▸ subset_rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h⟩)
      have hc := Finset.card_le_card hcover
      have h1 := Finset.card_union_le (F.filter (· ⊆ M) ∪ F.filter (Disjoint · M)) {U}
      have h2 := Finset.card_union_le (F.filter (· ⊆ M)) (F.filter (Disjoint · M))
      have h3 : ({U} : Finset (Finset α)).card = 1 := Finset.card_singleton U
      have h4 := Finset.card_sdiff_of_subset hMsub
      have h5 := hMne.card_pos
      omega
    · have hF' : F.erase U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      have hle : F.card ≤ 1 := by
        have := Finset.card_le_card (show F ⊆ {U} from fun A hA => by
          by_contra hAU
          exact hF ⟨A, Finset.mem_erase.mpr ⟨fun h => hAU (Finset.mem_singleton.mpr h), hA⟩⟩)
        simpa using this
      rcases Nat.eq_zero_or_pos F.card with h0 | h0
      · omega
      · obtain ⟨A, hA⟩ := Finset.card_pos.mp h0
        have := Finset.card_pos.mpr (hsub A hA).1
        have := Finset.card_le_card (hsub A hA).2
        omega

/-- **A laminar family on a nonempty finite set has fewer than twice as many members as the set
has elements.** If `F` is a family of nonempty subsets of a nonempty finite set `U`, any two of
whose members are nested or disjoint, then `F` has at most `2 * #U - 1` members. -/
theorem card_add_one_le_two_mul_card_of_laminar {U : Finset α} {F : Finset (Finset α)}
    (hU : U.Nonempty) (hsub : ∀ A ∈ F, A.Nonempty ∧ A ⊆ U)
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    F.card + 1 ≤ 2 * U.card := by
  have := card_le_two_mul_card_sub_one_of_laminar U.card U F rfl hsub hlam
  have := hU.card_pos
  omega

/-- **The laminar bound is attained.** At the two-element set and the family of its two singletons
and itself, the hypotheses of `Finset.card_add_one_le_two_mul_card_of_laminar` hold and the bound is
an equality. -/
theorem card_add_one_le_two_mul_card_of_laminar_nonvacuous :
    (Finset.univ : Finset (Fin 2)).Nonempty ∧
      (∀ A ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))),
        A.Nonempty ∧ A ⊆ (Finset.univ : Finset (Fin 2))) ∧
      (∀ A ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))),
        ∀ B ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))),
          A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
      ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))).card + 1 =
        2 * (Finset.univ : Finset (Fin 2)).card := by
  decide

end Finset
