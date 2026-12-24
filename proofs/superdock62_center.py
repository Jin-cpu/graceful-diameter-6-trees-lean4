"""Center-zero constructions for the literal hypotheses of Superdock 6.2.

Use one row per neighbor, including an empty row for each direct leaf.
Positive inputs are covered for all five possible counts of direct leaves.
A miss on a row containing zero says only that no rule here was selected.
"""

if __package__:
    from . import odd_arms, odd_degree, superdock62_four, superdock62_two, superdock62_recall
    from . import superdock62_two_lane, superdock62_return
else:
    import odd_arms, odd_degree, superdock62_four, superdock62_two, superdock62_recall
    import superdock62_two_lane, superdock62_return


def hypothesis(rows):
    """Test child counts, the two deep branches and the original two counts."""
    return (len(rows) % 2 == 1 and sum(len(r) % 2 == 0 for r in rows) == 4
            and all(type(v) is int and v >= 0 for r in rows for v in r)
            and sum(map(any, rows)) >= 2)


def _positive(rows, r):
    if r == 4 and len(rows) == 7:
        graph, center = odd_arms.build([row for row in rows if row])
        if center != 0:
            raise ValueError("unexpected center")
        n = len(graph)
        return [(a, b) for a in graph for b in sorted(graph[a]) if a < b] + [
            (0, i) for i in range(n, n+4)]
    method = (odd_degree.even_rows, superdock62_four.construct, superdock62_two.construct,
              superdock62_recall.construct, odd_degree.even_rows)[r]
    edges = method(rows)
    if edges is None:
        raise ValueError("missing positive case")
    return edges


def positive(rows):
    """All and only the hypotheses of SD62.positive. No zero entries."""
    rows = tuple(map(tuple, rows))
    if not hypothesis(rows) or any(0 in row for row in rows):
        return None
    return _positive(rows, rows.count(()))


def build(rows):
    """Return (method, undirected edges), distinguishing outside from miss."""
    rows = tuple(map(tuple, rows))
    if not hypothesis(rows):
        return "outside", None
    r = rows.count(())
    if all(0 not in row for row in rows):
        return "positive", _positive(rows, r)

    from .superdock62_uniform import uniform_edges
    from .superdock62_seam import four_leaf_edges
    if len({v%2 for row in rows for v in row if v}) == 1:
        edges = uniform_edges(rows)
        if edges is not None:
            return "uniform", edges
    if r == 4:
        tag, edges = "four", four_leaf_edges([row for row in rows if row])
    else:
        tag, edges = superdock62_two_lane.build(rows)
    if edges is not None:
        return tag, edges
    edges = superdock62_return.small_core_edges(rows)
    return ("small", edges) if edges is not None else ("miss", None)


def construct(rows):
    """Return a center-zero edge list or None when no construction applies."""
    return build(rows)[1]
