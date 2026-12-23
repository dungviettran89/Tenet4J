// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.util.ArrayList;
import java.util.List;

/**
 * Finds the JML comments of a Java file. {@link #code} is the text with every comment and literal
 * blanked, {@link #jml} is the text with everything but the content of JML comments blanked. Both
 * keep the length and the line breaks, so an offset means the same place in all three.
 */
final class JmlScanner {
    record Comment(int start, int end) { }

    final String source;
    final String code;
    final String jml;
    final List<Comment> comments = new ArrayList<>();
    /** Where comments such as {@code +KEY@} start. JML reads them only if the tool has that key. */
    final List<Integer> conditional = new ArrayList<>();

    JmlScanner(String source) {
        this.source = source;
        char[] code = source.toCharArray();
        char[] jml = blank(source);
        int length = source.length();
        int at = 0;
        while (at < length) {
            char c = source.charAt(at);
            int end;
            if (source.startsWith("//", at)) {
                end = source.indexOf('\n', at);
                end = end < 0 ? length : end;
                comment(at, end, end, jml);
            } else if (source.startsWith("/*", at)) {
                end = source.indexOf("*/", at + 2);
                end = end < 0 ? length : end + 2;
                comment(at, end, Math.max(at + 2, end - 2), jml);
            } else if (source.startsWith("\"\"\"", at)) {
                end = literalEnd(at + 3, "\"\"\"");
            } else if (c == '"' || c == '\'') {
                end = literalEnd(at + 1, String.valueOf(c));
                // A literal is code: leave its quotes, so that it does not count as blank.
                at++;
                end = Math.max(at, end - 1);
                erase(code, at, end);
                at = end + 1;
                continue;
            } else {
                at++;
                continue;
            }
            erase(code, at, end);
            at = end;
        }
        this.code = new String(code);
        this.jml = new String(jml);
    }

    private static char[] blank(String text) {
        char[] result = text.toCharArray();
        erase(result, 0, result.length);
        return result;
    }

    private static void erase(char[] text, int from, int to) {
        for (int i = from; i < to; i++) {
            if (text[i] != '\n' && text[i] != '\r') {
                text[i] = ' ';
            }
        }
    }

    private int literalEnd(int from, String quote) {
        for (int at = from; at < source.length(); at++) {
            if (source.charAt(at) == '\\') {
                at++;
            } else if (source.startsWith(quote, at)) {
                return at + quote.length();
            }
        }
        return source.length();
    }

    private void comment(int start, int end, int contentEnd, char[] jml) {
        if (start + 2 >= end || source.charAt(start + 2) != '@') {
            if (source.substring(start + 2, Math.min(end, start + 40)).matches("(?s)[+-][A-Za-z0-9_+-]*@.*")) {
                conditional.add(start);
            }
            return;
        }
        comments.add(new Comment(start, end));
        boolean lineStart = true;
        for (int i = start + 2; i < contentEnd; i++) {
            char c = source.charAt(i);
            if (c == '\n') {
                lineStart = true;
            } else if (lineStart && (c == '@' || Character.isWhitespace(c))) {
                continue;
            } else if (c == '@' && source.substring(i, contentEnd).chars().allMatch(x -> x == '@')) {
                break;
            } else {
                lineStart = false;
                jml[i] = c;
            }
        }
    }

    /** The JML comments that stand directly before the declaration or statement at {@code position}. */
    List<Comment> before(int position) {
        List<Comment> result = new ArrayList<>();
        int next = position;
        for (int i = comments.size() - 1; i >= 0; i--) {
            Comment comment = comments.get(i);
            if (comment.end() <= next) {
                if (!code.substring(comment.end(), next).isBlank()) {
                    break;
                }
                result.addFirst(comment);
                next = comment.start();
            }
        }
        return result;
    }
}
