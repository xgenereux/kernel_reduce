module

public import KernelReduce.Attr

/-!
# Twins of core functions

The twins generated here are what a tagged definition calls when it calls `l.foldl …`, `l.all …`
or `l.length` (`redirect`). A twin only calls the twins that exist when it is generated, so
callees come first (`List.reverseAux` before `List.reverse`, `List.elem` before `List.contains`,
…); the auxiliary definitions under a function's name (`List.range.loop`, `List.countP.go`,
`Nat.sqrt.iter`) get their twins with it.

A function is listed when its twin is generated without a warning, cannot panic, leaves no class
operation in its step when called at `Nat`, and makes the kernel at least 1.2 times faster on a
representative evaluation in each of three runs of `bench/CoreTwins.lean`, where candidates are
tried. A function that does not recurse is called four times per element in a loop over 2000
numbers, and the ratio is taken net of the empty loop. A function with class arguments
(`List.sum`, `List.contains`, `List.max?`, …) is measured at `Nat` through a tagged definition that
calls it, since its twin stays generic and is unfolded where it is called at `Nat` or `Bool`
(`unfoldTwins`).

Measured and left out: `Option.all` (1.19 in one run of three), `Nat.blt` (ratio 1.0: the kernel
unfolds it to `Nat.ble` either way), and `Nat.fold`, `Nat.foldRev`, `Nat.all`, `Nat.any` (1.0:
twin and function alike pass a new closure with a proof to each step, probably where the time
goes), which are in `measuredNoGain` so that neither the warning nor `@[kernel_reduce!]` points
them out. Not measured, and generic:
`List.lookup`, `List.eraseDups`, `List.isPrefixOf`, `List.isSuffixOf`, `List.erase`,
`List.insert`, `List.removeAll`, `List.idxOf` and the like; a twin of one of them, from
`@[kernel_reduce!]` or a tag, is specialised at call sites like the listed generic twins. Not
possible from a `module`: `Nat.toDigits` (3.5 times faster in a plain file, with
`Nat.toDigitsCore` and `Nat.digitChar` tagged first), since none of the three exposes its body;
the attribute refuses them here. Never: the functions the kernel evaluates by GMP
(`kernelNatFns`), whose twins would replace GMP by a loop, and functions that can panic
(`List.head!`, `Option.get!`).
-/

/-! ### `Option`, first: `List` functions return options -/

attribute [kernel_reduce] Option.getD Option.isSome Option.isNone Option.any
attribute [kernel_reduce] Option.map Option.bind Option.elim

/-! ### `List` -/

attribute [kernel_reduce] List.isEmpty List.head? List.length List.foldl List.foldr List.all
attribute [kernel_reduce] List.any List.map List.filter List.append List.reverseAux List.reverse
attribute [kernel_reduce] List.zipWith List.zip List.range List.replicate List.take List.drop
attribute [kernel_reduce] List.headD List.getLast List.getLast? List.getLastD List.flatten
attribute [kernel_reduce] List.flatMap List.and List.or List.find? List.countP List.takeWhile
attribute [kernel_reduce] List.dropWhile List.unzip List.zipIdx List.filterMap List.partition
attribute [kernel_reduce] List.span List.intersperse List.splitAt List.dropLast
-- generic over `[Add α]`, `[BEq α]`, `[Max α]`, `[Min α]`; specialised where called at `Nat`
attribute [kernel_reduce] List.sum List.elem List.contains List.count List.max? List.min?

/-! ### `Nat` -/

@[expose] public section

/-- The twin of `Nat.pred`, written by hand as the kernel's subtraction: the generated twin,
`Nat.rec 0 (fun n _ => n) n`, takes the literal apart and is 1.25 times slower. -/
def Nat.pred.raw (n : Nat) : Nat := Nat.sub n (nat_lit 1)

theorem Nat.pred.raw_eq (n : Nat) : Nat.pred.raw n = Nat.pred n := (Nat.pred_eq_sub_one).symm

theorem Nat.pred.raw_def : Nat.pred.raw = Nat.pred := funext Nat.pred.raw_eq

end

attribute [kernel_reduce] Nat.repeat Nat.sqrt Nat.testBit Nat.lcm

/-! ### `Bool`, `Prod` -/

attribute [kernel_reduce] Bool.toNat Prod.map
