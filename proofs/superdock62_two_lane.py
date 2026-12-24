"""Constructive root sweeps and a two-lane mixed-star calculus for SD62."""

from collections import Counter, defaultdict


def parity(value):
    return 0 if not value else 2 - value % 2


def counts(row):
    odds = sum(value % 2 for value in row)
    zeros = row.count(0)
    return odds, len(row) - odds - zeros, zeros


def turn(word):
    return word.translate(str.maketrans('RLUD', 'UDRL'))


def inverse(word):
    return word[::-1].translate(str.maketrans('RLUD', 'LRDU'))


def step(rank, length):
    return ('UD' if rank % 2 else 'RL') * (length // 2) + ('U' if rank % 2 else 'R') * (length % 2)


def stair(start, length):
    return ('UR' if start % 2 else 'RU') * (length // 2) + ('U' if start % 2 else 'R') * (length % 2)


def lane_indices(word, vertical):
    col = level = 0
    if vertical:
        word = turn(word)
    for letter in word:
        yield 2 * level if letter in 'RL' else 2 * col - 1
        col += (letter == 'R') - (letter == 'L')
        level += (letter == 'U') - (letter == 'D')


def owners(first, vertical):
    low, high = [], []
    for rank, letter in zip(lane_indices(first, False), first):
        (low if letter in 'RD' else high).append(rank)
    if not vertical:
        low, high = high, low
    out = [rank for pair in zip(low, high) for rank in pair]
    out.extend(low[len(high):])
    while len(out) < len(first):
        out.extend((-1, high[len(out) // 2]))
    return out


def realize(rows, restore, first, vertical, values, path, corner=None, pin=None, *, direct=()):
    degree = len(rows)
    total = sum(1 + len(row) + sum(row) for row in rows)
    low = bottom = degree // 2 + 1
    high = total - low
    edges = [(0, total - rank // 2 if rank % 2 == 0 else 1 + rank // 2)
             for rank in range(degree)]
    if pin is not None:
        half = pin // 2
        low, high, bottom = half+2, total-half-5, half+1
        edges = [(0, root) for root in (1, total-3, total-1, total)]
        edges += [(total, 2), (2, total-2)]
        edges += [(1, host) for host in range(3, low)]
        edges += [(1, host) for host in range(high+1, total-3)]

    def emit(word):
        nonlocal low, high, bottom
        for letter in word:
            host = high + bottom if letter in 'RL' else low - bottom
            label = low if letter in 'RD' else high
            assert low <= high and (0 <= host < low or high < host <= total)
            assert abs(label - host) == bottom + (high - low if letter in 'RU' else 0)
            edges.append((host, label))
            low += letter in 'RD'
            high -= letter in 'LU'
            bottom += letter in 'LD'

    emit(first)
    if direct:
        # A final odd number of alternating slots. Their differences fill
        # both ends in a prescribed permutation, not necessarily stepwise.
        advance = degree // 2 - (low - bottom)
        for j, rank in enumerate(direct):
            take_low = (j % 2 != vertical)
            label = low if take_low else high
            edges.append((edges[rank][1], label))
            low += take_low
            high -= not take_low
        bottom += len(direct) // 2 - advance
    if corner is None:
        corner = (degree // 2 + vertical, degree // 2 + (not vertical))
    assert (low - bottom, total - high - bottom) == corner
    if vertical:
        path = turn(path)
    surplus = list(values)
    for rank in lane_indices(path, vertical):
        assert 0 <= rank < len(values)
        surplus[rank] -= 1
    assert all(value >= 0 and not value % 2 for value in surplus)
    for letter, rank in zip(path, lane_indices(path, vertical)):
        emit(('UD' if letter in 'UD' else 'RL') * (surplus[rank] // 2) + letter)
        surplus[rank] = 0
    assert not any(surplus) and low == high + 1
    edges.extend((0, total + index + 1) for index in range(restore))
    return edges


def move(state, token):
    """Local identities. Directions are relative to the opening rank of the tile."""
    if state == 'N':
        if token == 1:
            yield 'N', 1, 'R'
        elif token == 2:
            yield 'E', 0, ''
        yield 'end', 1, 'R' * token
    elif state == 'D':
        if token == 1:
            yield 'DO', 0, ''
        else:
            yield 'DE' if token else 'DZ', 0, ''
        if not token:
            yield 'end', 1, ''
    elif state == 'E':
        if token != 1:
            yield 'D', 2, 'RUDR' if token else 'RR'
        else:
            yield 'EO', 0, ''
    elif state == 'DO':
        if token == 1:
            yield 'D', 2, 'UR'
    elif state in ('DE', 'DZ'):
        paid = 'RL' if state == 'DE' else ''
        if token == 2:
            yield 'N', 2, 'U' + paid + 'U'
        if token == 1:
            yield 'end', 2, 'U' + paid
    elif state == 'EO':
        if token == 1:
            yield 'EOO', 0, ''
        if token == 2:
            yield 'EOE', 0, ''
    elif state == 'EOO' and token == 1:
        yield 'EOOO', 0, ''
        yield 'end', 4, 'RRULU'
    elif state == 'EOOO' and token == 2:
        yield 'N', 5, 'RRULURR'
    elif state == 'EOE' and token == 2:
        yield 'EOEE', 0, ''
    elif state == 'EOEE' and token == 1:
        yield 'EOEEO', 0, ''
    elif state == 'EOEEO' and token == 2:
        yield 'N', 6, turn('UURDRULURR')
    elif state == 'end' and not token:
        yield 'end', 1, ''


def pay(rows, order, fixed=()):
    """Fold the finite slot algebra. Each coefficient carries its positive proof."""
    buckets = defaultdict(list)
    for rank, row in enumerate(rows):
        for value in row:
            buckets[rank, parity(value)].append(value)
    for index, value in enumerate(fixed):
        buckets[-2-index, parity(value)].append(value)
    order = [-2-index for index in range(len(fixed))] + order
    linear = []
    for rank in order:
        if rank == -1:
            buckets[rank, 0].append(0)
        if not linear or linear[-1][0] != rank:
            linear.append([rank, 0])
        linear[-1][1] += 1
    strips = defaultdict(list)
    for index, (rank, length) in enumerate(linear):
        strips[rank].append((length, index))
    pieces = [[] for _ in linear]
    margins = {}
    open_ends = []
    for rank, spans in strips.items():
        width, index = max(spans)
        holes, odds, evens = (len(buckets[rank, code]) for code in range(3))
        total = holes + odds + evens
        tail = total - width
        open_ends = [end for end in open_ends if end >= spans[0][1]]
        if tail > 6 or (tail and len(open_ends) >= 5):
            packed = [1] * odds + [2] * evens + [0] * holes
            cursor = 0
            for length, pos in spans:
                pieces[pos] = packed[cursor:cursor+length]
                cursor += length
            continue
        if tail:
            open_ends.append(spans[-1][1])
        spare = max(0, holes - evens - 4 - tail)
        pieces[index].extend([0] * spare)
        holes -= spare
        for code, amount in ((1, odds), (2, evens - holes)):
            pairs = max(0, (amount - tail - 4) // 2)
            pieces[index][:0] = [code] * (2 * pairs)
            if code == 1:
                odds -= 2 * pairs
            else:
                evens -= 2 * pairs
        mixed = max(0, min(holes, evens) - 4 - tail)
        pieces[index][:0] = [-2, -3] * mixed
        holes -= mixed
        evens -= mixed
        margins[rank] = (holes, odds, evens)
    symbols = []
    for index, (rank, length) in enumerate(linear):
        fixed = pieces[index]
        assert len(fixed) <= length
        pivot = min(1, length - len(fixed))
        codes = [-1] * pivot + fixed + [-1] * (length - len(fixed) - pivot)
        symbols.extend((rank, code) for code in codes)
    wires = {('N', ()): (None, 0)}
    for rank, code in symbols:
        after = {}
        for (state, ports), (proof, start) in wires.items():
            pending = dict(ports)
            if code == -1:
                bins = pending.pop(rank, margins[rank])
                letters = (1, 2, 0)
            elif code == -2:
                letters = (2 if state in ('N', 'DE', 'DZ') else 0,)
            elif code == -3:
                letters = (2 - proof[1],)
            else:
                letters = (code,)
            for token in letters:
                if code == -1:
                    if not bins[token]:
                        continue
                    rest = list(bins)
                    rest[token] -= 1
                    new = tuple(pending.items()) + (((rank, tuple(rest)),) if any(rest) else ())
                else:
                    new = ports
                for target, span, word in move(state, token):
                    key = target, new
                    if key not in after:
                        after[key] = ((proof, token, turn(word) if start % 2 else word), start + span)
        wires = after
        if not wires:
            return None
    result = wires.get(('N', ())) or wires.get(('D', ())) or wires.get(('end', ()))
    if not result:
        return None
    proof, span = result
    assert span == len(order)
    tokens, words = [], []
    while proof:
        proof, token, word = proof
        tokens.append(token)
        words.append(word)
    values = [buckets[rank, token].pop() for rank, token in zip(order, reversed(tokens))]
    return values, ''.join(reversed(words))


def split(ordinary, mode=0):
    front, wet, folded, shallow = [], [], [], []
    for row in ordinary:
        odds, evens, zeros = counts(row)
        if not odds + evens:
            shallow.append((row, 0))
        elif not zeros or (zeros <= evens and mode != 1):
            front.append((row, len(row)))
        elif (odds + (evens if mode == 1 else 0)) % 2:
            wet.append((row, odds + evens + (0 if mode == 1 else evens % 2)))
        else:
            folded.append((row, odds + evens + (0 if mode == 1 else evens % 2)))
    front.sort(key=lambda item: (counts(item[0])[0] % 2 == 0, -item[1]))
    folded.sort(key=lambda item: (counts(item[0])[0] < 2, -item[1]))
    if mode == 2:
        front.reverse()
        wet.reverse()
        folded.reverse()
    if mode == 3:
        front.sort(key=lambda item: (counts(item[0])[0] % 2, item[0].count(0)))
        wet.sort(key=lambda item: (counts(item[0])[0] % 2, -item[1]))
    return front, wet, folded, shallow


def cross(group, offset, extra=False):
    return ''.join(step(offset + index, len(row) - slots if extra else slots)
                   for index, (row, slots) in enumerate(group))


def hinge(group, offset):
    advance = ''.join(step(offset + index, slots - 1) for index, (_, slots) in enumerate(group))
    return advance + inverse(stair(offset, len(group)))


def sweep(start, wet, folded, shallow, back='', bridge=''):
    pivot = start + len(wet)
    outward = cross(wet, start) + hinge(folded, pivot)
    inward = inverse(stair(start, len(wet))) + back
    resweep = ''.join(step(start + index, len(row) - slots - 1)
                      for index, (row, slots) in enumerate(wet))
    return outward + inward + resweep + cross(folded + shallow, pivot, True) + bridge


def compact(row):
    active = len(row) - row.count(0)
    return active + active % 2


def order_key(row):
    odds, evens, zeros = counts(row)
    return (not any(row), zeros >= 2, zeros > evens, odds % 2, -evens, -odds, zeros)


def square(even, ordinary, flip=False, mode=0):
    front, wet, folded, shallow = split(ordinary, mode)
    live = sorted((row for row in even if any(row)), key=order_key)
    dead = sorted((row for row in even if not any(row)), key=len)
    if not live:
        lead, anchor = dead.pop(), dead.pop()
    elif len(live) >= 2:
        lead = live.pop(0)
        anchor = live.pop()
    else:
        lead = live.pop()
        anchor = dead.pop()
    middle = sorted(live + dead, key=lambda row: (row.count(0) >= 2, order_key(row)))
    if flip:
        lead, anchor = anchor, lead
        middle.reverse()
    if mode == 2:
        middle.reverse()
    if mode == 3:
        if middle[0]:
            lead, middle[0] = middle[0], lead
        if middle[1]:
            anchor, middle[1] = middle[1], anchor
    block = [lead, *middle, anchor]
    lengths = [len(row) for row in block]
    back = ''
    fringe = 0
    for index in range(3, -1, -1):
        lower = max(2 if index in (0, 3) else 0, compact(block[index]))
        if lengths[index] == lower:
            break
        lengths[index] = lower
        fringe += 1
    last = len(front) + 4
    back = inverse(stair(last - fringe, fringe))
    back += ''.join(step(last - 4 + index, len(block[index]) - lengths[index] - 1)
                    for index in range(4 - fringe, 4))
    lead_count, left_count, right_count, anchor_count = lengths
    main = (step(0, lead_count - 1) + step(1, left_count) + 'RU' +
            step(2, right_count) + step(3, anchor_count - 1))
    word = cross(front, 0) + (turn(main) if len(front) % 2 else main)
    word += sweep(last, wet, folded, shallow, back)
    rows = [row for row, _ in front] + block + [row for row, _ in wet + folded + shallow]
    return rows, 0, word, True


def shifted(even, ordinary, mode=0):
    active = sorted((row for row in even if row), key=order_key, reverse=mode in (1, 3))
    anchor = active.pop(0)
    partner = active.pop() if active else ()
    front, wet, folded, shallow = split(ordinary, mode)
    if mode == 3 and wet:
        pivot, _ = wet.pop(0)
    elif front:
        pivot, _ = front.pop(0)
    elif wet:
        pivot, _ = wet.pop(0)
    elif folded:
        pivot, _ = folded.pop(0)
    else:
        pivot, _ = shallow.pop(0)
    extra = len(anchor) - max(2, compact(anchor))
    middle = step(1, len(anchor) - extra - 1) + step(2, len(partner)) + 'U'
    first = step(0, len(pivot)) + middle
    tail = front + wet + folded + shallow
    paid = cross(front, 0) + sweep(len(front), wet, folded, shallow)
    if extra:
        paid = sweep(0, wet, folded, shallow, step(1, extra)) if not front else step(1, extra) + paid
    rows = [pivot, anchor, partner] + [row for row, _ in tail]
    rows[3::2], rows[4::2] = rows[4::2], rows[3::2]
    return rows, 2, first + paid, False


def splice(rows, restore, first, corner_rank, displaced=False):
    """Put the remaining root charges in front of the star charges."""
    degree = len(rows)
    order = owners(first, True)
    used = Counter(order)
    slots, residual = [], []
    for index, row in enumerate(rows):
        left = len(row) - used[index]
        assert 0 <= left <= row.count(0)
        assert index >= corner_rank or not left
        slots.append(row[left:])
        if index >= corner_rank:
            residual.append(left)
    vertical = bool(corner_rank % 2)
    corner = ((corner_rank + 1) // 2, corner_rank // 2)
    if displaced:
        assert corner_rank == degree
        vertical = False
        corner = (degree // 2, degree // 2 + 1)
        order = owners(first, False)
    payment = pay(slots, order, residual)
    if payment is None:
        return None
    return realize(rows, restore, first, vertical, *payment, corner=corner)


def strip(row, mode):
    odds, evens, zeros = counts(row)
    if not odds + evens:
        return 0
    if mode == 'bare':
        return odds + evens
    if mode == 'pair':
        return odds + evens + min(zeros, evens)
    if mode == 'even':
        return min(len(row), compact(row))
    if mode == 'odd':
        return odds + evens + int(not (odds + evens) % 2 and zeros > 0)
    return len(row)


def open_strip(even, ordinary, mode, reverse=False):
    """Cross odd deposits, fold even deposits, and expose the seam as a single list."""
    leaves = even.count(())
    restore = 2 if leaves >= 2 else 0
    core = sorted((row for row in even if row), key=order_key, reverse=reverse)
    core += [()] * (leaves - restore)
    pre, wet, fold, dry = [], [], [], []
    for row in ordinary + core:
        width = strip(row, mode)
        if not width:
            dry.append((row, 0))
        elif width % 2:
            (pre if width == len(row) else wet).append((row, width))
        else:
            fold.append((row, width))
    def key(item):
        row, width = item
        return (len(row) % 2, counts(row)[0] % 2, width, len(row))
    pre.sort(key=key, reverse=reverse)
    wet.sort(key=key, reverse=reverse)
    fold.sort(key=key, reverse=reverse)
    dry.sort(key=lambda item: (not bool(item[0]), len(item[0]) % 2, len(item[0])), reverse=reverse)
    group = pre + wet + fold + dry
    first = cross(pre + wet, 0) + hinge(fold, len(pre) + len(wet))
    first += inverse(stair(len(pre), len(wet)))
    return splice([row for row, _ in group], restore, first, len(pre))


def final_pair(even, ordinary, flip=False, mode=0):
    core = sorted((row for row in even if row), key=order_key, reverse=flip)
    if len(core) == 1:
        core.append(())
    front, wet, folded, shallow = split(ordinary, mode)
    if flip:
        front.reverse()
        wet.reverse()
        folded.reverse()
    group = front + wet + folded + shallow
    index = len(ordinary)
    prefix = cross(front, 0) + sweep(len(front), wet, folded, shallow)
    rows = [row for row, _ in group] + core
    left, right = core
    block = step(1, len(left) - 1) + step(2, len(right)) + 'U'
    return splice(rows, 2, prefix + block, index + 2, True)


def return_square(even, ordinary, mode=0):
    """An all-even active fold followed by a square in the residual layer."""
    front, wet, folded, shallow = split(ordinary, mode)
    eligible = sorted((row for row in even if row.count(0) >= 2), key=order_key)
    if len(eligible) < 2:
        return None
    block = list(even)
    left, right = eligible[0], eligible[-1]
    block.remove(left)
    block.remove(right)
    block.sort(key=order_key)
    block = [left, *block, right]
    if mode == 1:
        block.reverse()
    flats = [(row, compact(row)) for row in block]
    start = len(front) + len(wet)
    prefix = cross(front + wet, 0)
    active = folded + flats
    limit = len(active)
    while limit and not active[limit-1][1]:
        limit -= 1
    if any(not width for row, width in active[:limit]):
        return None
    prefix += hinge(active[:limit], start) + inverse(stair(len(front), len(wet)))
    prefix += ''.join(step(len(front) + index, len(row) - width - 1)
                      for index, (row, width) in enumerate(wet))
    prefix += cross(folded, start, True)
    offset = start + len(folded)
    lead, inner, outer, last = (len(row)-width for row, width in flats)
    body = step(0, lead-1) + step(1, inner) + 'RU' + step(2, outer) + step(3, last-1)
    word = prefix + (turn(body) if offset % 2 else body) + cross(shallow, offset+4, True)
    rows = [row for row, _ in front + wet + active + shallow]
    return apply_frame((rows, 0, word, True))


def ribbon(even, ordinary, reflect=False, middle=False, crossed=False):
    """A through-square with a central reversal, or an outside double turn."""
    front, wet, folded, shallow = split(ordinary)
    if reflect:
        front.reverse()
        wet.reverse()
    block = sorted(even, key=lambda row: (not any(row), row.count(0) > 0,
                   counts(row)[0] % 2 == 0, -sum(map(bool, row)), -len(row)))
    if crossed:
        block[0], block[1] = block[1], block[0]
    if middle:
        block = [block[0], block[1], block[3], block[2]]
    if reflect:
        block.reverse()
    if not block[0] or not block[3]:
        return None
    if middle:
        main = 'RUDRUU' if not reflect else 'RRULRU'
    else:
        main = 'RURDLURU'
    if not middle and any(not row for row in block):
        return None
    if middle and block[2 - int(reflect)]:
        return None
    offset = len(front) + len(wet)
    prefix = cross(front + wet, 0) + hinge(folded, offset)
    prefix += inverse(stair(len(front), len(wet)))
    prefix += ''.join(step(len(front) + index, len(row) - width - 1)
                      for index, (row, width) in enumerate(wet))
    prefix += cross(folded, offset, True)
    offset += len(folded)
    chunks = []
    seen = set()
    for owner, letter in zip(lane_indices(main, False), main):
        if owner not in seen:
            chunks.append(step(owner, len(block[owner])-2))
            seen.add(owner)
        chunks.append(letter)
    main = ''.join(chunks)
    rows = [row for row, _ in front + wet + folded] + block + [row for row, _ in shallow]
    word = prefix + (turn(main) if offset % 2 else main) + cross(shallow, offset+4, True)
    return apply_frame((rows, 0, word, True))


def loop_square(even, ordinary, flip=False, outer=False, mixed=False):
    """Pay the entire four-row block at the fold, with outside anchors on ranks 0,3."""
    front, wet, folded, shallow = split(ordinary)
    front.sort(key=lambda item: (counts(item[0])[0] % 2, item[1]), reverse=not flip)
    wet.sort(key=lambda item: (counts(item[0])[0] % 2, item[1]), reverse=flip)
    block = sorted((row for row in even if row), key=order_key)
    if mixed and len(block) > 2:
        block[1], block[2] = block[2], block[1]
    if outer:
        block[0], block[1] = block[1], block[0]
    first, last = block[:2]
    inside = block[2:] + [()] * even.count(())
    if flip:
        first, last = last, first
        inside.reverse()
    block = [first, *inside, last]
    upper = [compact(row) for row in block]
    upper[0] = max(2, upper[0])
    upper[3] = max(2, upper[3])
    offset = len(front)
    body = (step(0, upper[0]-1) + step(1, upper[1]) + 'RU' +
            step(2, upper[2]) + step(3, upper[3]-1))
    word = cross(front, 0) + (turn(body) if offset % 2 else body)
    word += cross(wet, offset + 4) + hinge(folded, offset + 4 + len(wet))
    word += inverse(stair(offset + 4, len(wet)))
    debt = [len(row)-width for row, width in zip(block, upper)]
    border = 4
    while border and debt[border-1]:
        border -= 1
    if any(debt[:border]):
        return None
    word += inverse(stair(offset + border, 4 - border))
    word += ''.join(step(offset + idx, debt[idx]-1) for idx in range(border, 4))
    word += ''.join(step(offset+4+idx, len(row)-width-1) for idx, (row, width) in enumerate(wet))
    word += cross(folded + shallow, offset+4+len(wet), True)
    rows = [row for row, _ in front] + block + [row for row, _ in wet + folded + shallow]
    return apply_frame((rows, 0, word, True))


def apply_frame(frame):
    rows, restore, first, vertical = frame
    order = owners(first, vertical)
    assert Counter(rank for rank in order if rank >= 0) == Counter({idx: len(row) for idx, row in enumerate(rows)})
    payment = pay(rows, order)
    if payment is None:
        return None
    return realize(rows, restore, first, vertical, *payment)


def pinned(even, ordinary):
    if len(ordinary) != 1 or len(ordinary[0]) != 1:
        return None
    wide = next(row for row in even if row)
    amount, = ordinary[0]
    if not amount:
        return None
    order = [0, 1] + [0] * (len(wide)-1)
    payment = pay([wide, (amount-1,)], order)
    if payment is None:
        return None
    return realize([wide, (amount,), (), ()], 1, '', False, *payment,
                   corner=(1, 4), pin=len(wide))


def build(tree):
    if any(type(value) is not int or value < 0 for row in tree for value in row):
        raise ValueError('expected nonnegative integer entries')
    even = [tuple(sorted(row)) for row in tree if len(row) % 2 == 0]
    ordinary = sorted(tuple(sorted(row)) for row in tree if len(row) % 2)
    if len(even) != 4 or len(ordinary) % 2 != 1 or sum(map(any, tree)) < 2:
        raise ValueError('expected a diameter-six tree satisfying Hyp')
    leaves = even.count(())
    if leaves == 4:
        raise ValueError('expected at least one nonempty even row')
    answer = open_strip(even, ordinary, 'bare')
    if answer is not None:
        return 'bare', answer
    answer = open_strip(even, ordinary, 'pair', True)
    if answer is not None:
        return 'pair', answer
    answer = open_strip(even, ordinary, 'odd')
    if answer is not None:
        return 'odd', answer
    answer = open_strip(even, ordinary, 'even', True)
    if answer is not None:
        return 'even', answer
    if leaves >= 2:
        answer = apply_frame(shifted(even, ordinary))
        if answer is not None:
            return 'shift', answer
        answer = final_pair(even, ordinary)
        if answer is not None:
            return 'endpair', answer
        if leaves == 2:
            answer = final_pair(even, ordinary, True)
            if answer is not None:
                return 'flip', answer
        if leaves == 3:
            answer = pinned(even, ordinary)
            if answer is not None:
                return 'pin', answer
        answer = shifted_rule(even, ordinary)
        if answer is not None:
            return 'two-lane', answer
    if leaves <= 2:
        answer = apply_frame(square(even, ordinary))
        if answer is not None:
            return 'square', answer
        answer = apply_frame(square(even, ordinary, True))
        if answer is not None:
            return 'reverse', answer
        if leaves < 2:
            answer = ribbon(even, ordinary, middle=bool(leaves))
            if answer is not None:
                return 'ribbon', answer
            answer = ribbon(even, ordinary, True, bool(leaves))
            if answer is not None:
                return 'reflect', answer
            answer = ribbon(even, ordinary, False, bool(leaves), True)
            if answer is not None:
                return 'cross', answer
        answer = loop_square(even, ordinary, True, True)
        if answer is not None:
            return 'hinge', answer
        answer = loop_square(even, ordinary, mixed=True)
        if answer is not None:
            return 'inside', answer
        answer = (return_square(even, ordinary) or return_square(even, ordinary, 1)
                  or return_square(even, ordinary, 2))
        if answer is not None:
            return 'residual', answer
        answer = (apply_frame(square(even, ordinary, False, 1)) or apply_frame(square(even, ordinary, True, 1))
                  or apply_frame(square(even, ordinary, False, 2)) or apply_frame(square(even, ordinary, True, 2))
                  or apply_frame(square(even, ordinary, False, 3)) or apply_frame(square(even, ordinary, True, 3)))
        if answer is not None:
            return 'parity-square', answer
    return 'miss', None


def shifted_rule(even, ordinary):
    return (apply_frame(shifted(even, ordinary, 1)) or apply_frame(shifted(even, ordinary, 2))
            or apply_frame(shifted(even, ordinary, 3)) or final_pair(even, ordinary, False, 1)
            or final_pair(even, ordinary, True, 1) or final_pair(even, ordinary, False, 3))


def construct(tree):
    return build(tree)[1]
