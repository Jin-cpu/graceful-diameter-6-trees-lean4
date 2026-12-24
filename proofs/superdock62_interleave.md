# Expandable two-phase row connectors

[superdock62_interleave.py](superdock62_interleave.py) gives a sufficient
construction for four even-length rows and an odd number of odd-length rows
when all positive star sizes have one common parity. It is used as a fallback
by [uniform_edges](superdock62_uniform.py).

For a row let a be its active-star count and z its zero count. Reduce each
positive count to one or two according to parity, keeping zero separate.
The five possible even-row types are B=(0,0), X=(2,0), Y=(0,2), D=(2,2)
and C=(1,1). The ordinary types are O=(1,0), I=(1,2), J=(2,1) and S=(0,1).
Unordered quadruples of the five even types give 70 reduced cores.

## Paths and reflection

At (x,y), a horizontal step charges rank 2y and a vertical step charges
rank 2x-1. Start the active path at (0,0). The zero path is first computed
in reflected coordinates from the other corner. Its charge vector must
reverse to the required zero quotas. Both paths end on the balanced
staircase, where x-y is zero or one, and must meet after reflection.

The search uses at most eleven ranks. A fast recurrence retains one path
per endpoint and charge vector. If that finds no suitable connector, a
second forward recurrence retains every path of that bounded model.
Different paths with equal charge vectors can offer different insertion
sites. Exhaustiveness applies to the bounded model with charges at most
two per rank. It establishes no nonexistence result for general labelings.

## Repeating a pair of ordinary rows

Inserting RU or UR translates the later part of a path by (1,1) and raises
its charged ranks by two. An excursion adds the translated return DL or LD
and leaves the final endpoint unchanged. Match the charge function before
and after one insertion with the function obtained by inserting two new
rank quotas at a cut.

This one-pair test certifies every repetition count. For a charge function
f on integer ranks define S f(r)=f(r-2), and let

~~~text
F_g = p + S^g q + (1 + S + ... + S^(g-1)) b.
~~~

If F_0 and F_1 equal the corresponding desired functions, their differences
give the equality for every g by induction. A two-step block translated
repeatedly by (1,1) has precisely this charge form. An excursion has the
same form after combining its translated middle section and its two end
blocks. The proof accommodates the temporary rank -1 near a corner.

[Superdock62Insert.lean](../lean/GracefulDiam6/Superdock62Insert.lean) proves
`expand`, `expand_at` and `insert_sound` for arbitrary integer-indexed charge
functions. It also proves that g repetitions of a charged pair insert
exactly 2g equal quotas and translate every later original rank by 2g.
The path geometry and the extraction of these identities by the Python
connector search have not been formalized in Lean.

For I insert a single crossing into the active path and an excursion into
the zero path. For J exchange their roles. When both are inserted, the
sites must occur in compatible order on both paths and in rank order.
The constructor checks these conditions. Increasing the actual positive
counts by even amounts uses inverse pairs at a visited line.

## Realizing the tree

Place the active stars in the order determined by the first path, keeping
low and high deposits alternating. The second path assigns all root zero
quotas and reaches the corner for the active slots. Finish with the existing
all-odd or all-even leaf walk. Any unused O rows precede the block and
unused S rows follow it. The fallback also allows one O and one S together
inside the bounded connector.

## Audit and limits

The independent audit replays every accepted path with fresh charge counts,
checks both endpoints, and reconstructs the tree from undirected labeled
edges. With `--limit 6` it verifies 4,322 path schemes, including additional
tests with up to 101 I rows and 100 J rows. There are 16,928 independent
graph checks. Another 898 bounded tests have no connector from this
sufficient search. These figures include repeated cores with different
ordinary-row parameters. They do not give a coverage percentage for all
Superdock 6.2 trees.

~~~powershell
python -B audit/check_superdock62_interleave.py --limit 6
~~~

No complete classification of even-row profiles is claimed. Finite tests
and a charge-expansion theorem alone do not prove that every input admits
a suitable base connector.
