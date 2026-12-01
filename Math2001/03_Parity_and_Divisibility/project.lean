import Library.Basic
import Library.Tactic.ModEq
import Library.Theory.ModEq.Defs

math2001_init

theorem sq_mod_four (n : ℤ) : n ^ 2 ≡ 0 [ZMOD 4] ∨ n ^ 2 ≡ 1 [ZMOD 4] := by
  mod_cases hn : n % 4
  · left
    calc
      n ^ 2 ≡ 0 ^ 2 [ZMOD 4] := by rel [hn]
      _ = 0 := by numbers
  · right
    calc
      n ^ 2 ≡ 1 ^ 2 [ZMOD 4] := by rel [hn]
      _ = 1 := by numbers
  · left
    calc
      n ^ 2 ≡ 2 ^ 2 [ZMOD 4] := by rel [hn]
      _ = 0 + 4 * 1 := by numbers
      _ ≡ 0 [ZMOD 4] := by extra
  · right
    calc
      n ^ 2 ≡ 3 ^ 2 [ZMOD 4] := by rel [hn]
      _ = 1 + 4 * 2 := by numbers
      _ ≡ 1 [ZMOD 4] := by extra

example (a b : ℤ) : a ^ 2 + b ^ 2 ≡ 0 [ZMOD 4] ∨ a ^ 2 + b ^ 2 ≡ 1 [ZMOD 4]
    ∨ a ^ 2 + b ^ 2 ≡ 2 [ZMOD 4] := by
  obtain h1 | h1 := sq_mod_four a
  · obtain h2 | h2 := sq_mod_four b
    · left
      calc
        a ^ 2 + b ^ 2 ≡ 0 + 0 [ZMOD 4] := by rel [h1, h2]
        _ = 0 := by numbers
    · right
      left
      calc
        a ^ 2 + b ^ 2 ≡ 0 + 1 [ZMOD 4] := by rel [h1, h2]
        _ = 1 := by numbers
  · obtain h2 | h2 := sq_mod_four b
    · right
      left
      calc
        a ^ 2 + b ^ 2 ≡ 1 + 0 [ZMOD 4] := by rel [h1, h2]
        _ = 1 := by numbers
    · right
      right
      calc
        a ^ 2 + b ^ 2 ≡ 1 + 1 [ZMOD 4] := by rel [h1, h2]
        _ = 2 := by numbers
